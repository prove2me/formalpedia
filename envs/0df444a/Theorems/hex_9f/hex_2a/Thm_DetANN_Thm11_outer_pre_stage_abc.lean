-- Prove2me | Theorems.hex_9f.hex_2a.Thm_DetANN_Thm11_outer_pre_stage_abc
-- name    : DetANN.Thm11.outer_pre_stage_abc
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:09:00.440057+00:00
-- url     : https://prove2.me/theorems/9f2a68a4-0c40-445f-a37e-ad419bf56976
-- title:
--   Theorem 1.1, outer preprocessing: everything before the inner runs
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerPreMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). Assume $C_p\ge1$. For $n\ge2$, $1\le d\le n$, injective $P:[n]\to\mathbb R^d$ and $\varepsilon\in(0,1)$, the program started on the input layout of $P$ reaches pc $1578$ after $u\le\mathrm{TA}+2t+\mathrm{TB}+n\,\mathrm{Bpt}+1$ steps, with $m$ minimal and $t+(n+1)\mathrm{TE}\le2^{\mathrm{JA}}$ as in `outer_pre_stage_ar`. Every window $W_v$, $v<d'$, then agrees on $[-R_3,R_3]$ with the input layout of the inner points `innerPts` with parameter $\varepsilon/100$; $W_T$ holds $2^m$, $2^k$, the greedy signs, zero padding and bounded integer cells with room for one more `ev` run; and the tables, the input and the parameter pointers are as listed.
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.Supplement.Thm32

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- **Phases A–C.** -/
lemma outer_pre_stage_abc (hCp : 1 ≤ Cp) (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (hP : Function.Injective P) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (u t m : ℕ) (wB bT RT R3 : ℤ),
      RT = RTA c0 n d ε ∧
      R3 = ((n + 16 ^ walkLen ε * 2 ^ m + X3 + 1 : ℕ) : ℤ) *
        2 ^ (2 ^ cB Cb K Cp n (16 ^ walkLen ε * 2 ^ m) (ε * (1 / 100))) ∧
      u ≤ TA c0 n d ε + 2 * t + TB Cb K Cp n (dpOf d) (16 ^ walkLen ε) (2 ^ m) (ε * (1 / 100)) +
        (n * Bpt (Nat.clog 2 d) (2 ^ m) (16 ^ walkLen ε) + 1) ∧
      t + (n + 1) * TE (2 ^ m) (Nat.clog 2 d) ≤ 2 ^ JA c0 n d ε ∧
      ((c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ) ≤ 2 ^ m * (tauOf ε * tauOf ε)) ∧
      (∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) <
        (c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ)) ∧
      (run Q (inputState P ε) detTape u).core.pc = 1578 ∧ (run Q (inputState P ε) detTape u).halted = false ∧
      (run Q (inputState P ε) detTape u).work = u ∧
      -- pointers
      (run Q (inputState P ε) detTape u).core.ptrs 0 = 0 ∧ (run Q (inputState P ε) detTape u).core.ptrs 1 = 1 ∧
      (run Q (inputState P ε) detTape u).core.ptrs 2 = 2 ∧ (run Q (inputState P ε) detTape u).core.ptrs 3 = n ∧
      (run Q (inputState P ε) detTape u).core.ptrs 4 = d ∧
      (run Q (inputState P ε) detTape u).core.ptrs 5 = ((dpOf d : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q (inputState P ε) detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 15 = 64 ∧ (run Q (inputState P ε) detTape u).core.ptrs 36 = wB ∧
      (run Q (inputState P ε) detTape u).core.ptrs 40 = wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 46 = bT ∧
      (run Q (inputState P ε) detTape u).core.ptrs 51 = ((2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 52 = ((16 ^ walkLen ε * 2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 57 = bT + RT + R3 + 1 ∧
      (run Q (inputState P ε) detTape u).core.ptrs 58 = 2 * R3 + 1 ∧
      -- the inner windows
      (∀ v : ℕ, v < dpOf d → ∀ z, |z| ≤ R3 →
        (run Q (inputState P ε) detTape u).core.mem (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (inputState (innerPts n (Nat.clog 2 d) d (2 ^ m) (16 ^ walkLen ε)
            (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
              (diffSet (Nat.clog 2 d) P) (2 ^ m)) (Jw (Nat.clog 2 d) ε) (xin P ε) v) (ε * (1 / 100))).core.mem z ∧
        (run Q (inputState P ε) detTape u).integerMemory (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (inputState (innerPts n (Nat.clog 2 d) d (2 ^ m) (16 ^ walkLen ε)
            (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
              (diffSet (Nat.clog 2 d) P) (2 ^ m)) (Jw (Nat.clog 2 d) ε) (xin P ε) v) (ε * (1 / 100))).integerMemory z) ∧
      -- the window `W_T`
      (run Q (inputState P ε) detTape u).integerMemory bT = ((2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).integerMemory (bT + 1) = ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (∀ (ℓ : Fin (2 ^ m)) (r : Fin (2 ^ Nat.clog 2 d)),
        (run Q (inputState P ε) detTape u).core.mem
            (bT + (-(2 ^ Nat.clog 2 d : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ Nat.clog 2 d + r))) =
          signOf (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
            (diffSet (Nat.clog 2 d) P) (2 ^ m) ℓ r)) ∧
      (∀ r : ℕ, d ≤ r → r < 2 ^ Nat.clog 2 d → (run Q (inputState P ε) detTape u).core.mem (bT + (-1 - (r : ℤ))) = 0) ∧
      (∀ z, |z| ≤ RT → |(run Q (inputState P ε) detTape u).integerMemory (bT + z)| ≤
        ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) (Nat.clog 2 d))) ∧
      ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) (Nat.clog 2 d)) * 2 ^ TE (2 ^ m) (Nat.clog 2 d) ≤ RT ∧
      -- tables, input, parameters
      (∀ i : ℕ, i < n → (run Q (inputState P ε) detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      (∀ (v : Fin (2 ^ Nat.clog 2 d)) (w : Fin (16 ^ walkLen ε)),
        (run Q (inputState P ε) detTape u).integerMemory (wB + ((v : ℕ) * 16 ^ walkLen ε + w : ℕ)) =
          ((annTuples (Nat.clog 2 d) ε v (finFunctionFinEquiv.symm w) : ℕ) : ℤ)) ∧
      (∀ j : ℕ, j < dpOf d → (run Q (inputState P ε) detTape u).integerMemory
        (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + j) = (j : ℤ) * ((2 ^ m : ℕ) : ℤ)) ∧
      (∀ (i : Fin n) (c : Fin d), (run Q (inputState P ε) detTape u).core.mem (1 + ((i : ℕ) * d + c : ℕ)) = P i c) ∧
      (run Q (inputState P ε) detTape u).integerMemory 0 = n ∧
      (run Q (inputState P ε) detTape u).integerMemory 1 = d ∧
      -- geometry
      64 + (n : ℤ) ≤ wB ∧ wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ) ≤ bT - RT ∧
      1 + ((n * d : ℕ) : ℤ) ≤ bT - RT ∧ 0 ≤ RT ∧ 1 ≤ R3 ∧ ((n * (16 ^ walkLen ε * 2 ^ m) : ℕ) : ℤ) ≤ R3 := by sorry

end DetANN.Thm11
