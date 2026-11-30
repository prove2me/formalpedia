-- Prove2me | Theorems.hex_af.hex_95.Thm_DetANN_Thm11_outer_pre_phase_b
-- name    : DetANN.Thm11.outer_pre_phase_b
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:08:10.469742+00:00
-- url     : https://prove2.me/theorems/af95b6c0-8e8e-53b1-873a-634792012d9c
-- title:
--   Theorem 1.1, outer preprocessing: phase B (inner windows and their headers)
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerPreMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). From pc $1299$ with $L$ in $W_T$, the program reaches pc $1373$ within $\mathrm{TB}$ steps. It has computed $M=16^\ell L$, $c=\mathrm{cB}$, the inner radius $R_3=(n+M+X_3+1)2^{2^c}$, the first centre $b_0=b_T+R_T+R_3+1$ and the spacing $2R_3+1$, written the table $jL$ ($j<d'$), and the headers ($\delta$, $n$, $M$) of all windows $W_v$, $v<d'$; nothing else changed (`F11`).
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
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- **Phase B.** -/
lemma outer_pre_phase_b (n dp W16 L : ℕ) (δ : ℝ) (bT RT wLB : ℤ) (hRT : 0 ≤ RT) (hwb : wLB + dp ≤ bT) (s : State)
    (hpc : s.core.pc = 1299) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1)
    (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n) (h5 : s.core.ptrs 5 = dp) (h8 : s.core.ptrs 8 = W16)
    (h40 : s.core.ptrs 40 = wLB) (h45 : s.core.ptrs 45 = RT) (h46 : s.core.ptrs 46 = bT)
    (hL : s.integerMemory bT = L) (r4 : s.core.regs 4 = δ) :
    ∃ u, u ≤ TB Cb K Cp n dp W16 L δ ∧ (run Q s detTape u).core.pc = 1373 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧ (run Q s detTape u).core.ptrs 9 = 0 ∧
      (run Q s detTape u).core.ptrs 23 = dp ∧
      (run Q s detTape u).core.ptrs 44 = ((2 ^ cB Cb K Cp n (W16 * L) δ : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 51 = L ∧ (run Q s detTape u).core.ptrs 52 = ((W16 * L : ℕ) : ℤ) ∧
      (run Q s detTape u).core.ptrs 57 =
        bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 ∧
      (run Q s detTape u).core.ptrs 58 =
        2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1 ∧
      (run Q s detTape u).core.ptrs 60 = 1 ∧
      (∀ j : ℕ, j < dp → (run Q s detTape u).integerMemory (wLB + j) = (j : ℤ) * L) ∧
      (∀ v' : ℕ, v' < dp →
        (run Q s detTape u).core.mem (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1)) = δ ∧
        (run Q s detTape u).integerMemory (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1)) = n ∧
        (run Q s detTape u).integerMemory (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1 +
          v' * (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) + 1) = ((W16 * L : ℕ) : ℤ)) ∧
      F11 BP BR
        (HdMem (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1)
          (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) dp)
        (fun z => (wLB ≤ z ∧ z < wLB + dp) ∨
          HdIM (bT + RT + ((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ) + 1)
            (2 * (((n + W16 * L + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n (W16 * L) δ)) + 1) dp z)
        s (run Q s detTape u) := by sorry

end DetANN.Thm11
