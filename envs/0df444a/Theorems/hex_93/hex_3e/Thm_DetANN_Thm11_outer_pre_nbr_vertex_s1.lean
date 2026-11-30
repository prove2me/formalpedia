-- Prove2me | Theorems.hex_93.hex_3e.Thm_DetANN_Thm11_outer_pre_nbr_vertex_s1
-- name    : DetANN.Thm11.outer_pre_nbr_vertex_s1
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:07:54.478385+00:00
-- url     : https://prove2.me/theorems/933edc8f-5cca-51ad-bccf-52b1923b3e9f
-- title:
--   Theorem 1.1, outer preprocessing: one vertex of the neighbour table (one copy)
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerPreMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). Started at pc $102$ (the body of the vertex loop) with modulus $m_2=M$ in pointer $11$, multiplicity $s=1$ in pointer $13$ (used when $k$ is even), copy counter $b<1$, coordinates $x,y<M$ of the current vertex, coordinate tables `VTab` at $X_B$, and output pointer $p$ with $X_B+2M\le p$, $p+16\le n_A$, the program returns to pc $102$ within $420$ steps. It has advanced the vertex counter, $p\mapsto p+16$, stored $p$ at $n_A+v$, and written the codes $\mathrm{nbEnc}(M,1,x,y,o)$ of the $8$ neighbours $o<8$ of $(x,y)$ in the Lemma 7.1 graph at $p+o$ and $p+o+8$; nothing else changed (`F11`).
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

/-- **One vertex** of the neighbour table, `s = 1`. -/
lemma outer_pre_nbr_vertex_s1 (M : ℕ) (XB nA p : ℤ) (x y b v : ℕ) (s : State) (hpc : s.core.pc = 102)
    (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2)
    (h11 : s.core.ptrs 11 = M) (h13 : s.core.ptrs 13 = 1) (h17 : s.core.ptrs 17 = XB)
    (h18 : s.core.ptrs 18 = XB + M) (h19 : s.core.ptrs 19 = x) (h22 : s.core.ptrs 22 = nA)
    (h23 : s.core.ptrs 23 = v) (h24 : s.core.ptrs 24 = p) (h25 : s.core.ptrs 25 = y)
    (h26 : s.core.ptrs 26 = b) (hb : b < 1) (hx : x < M) (hy : y < M) (hT : VTab s M 1 XB)
    (hs1 : XB + 2 * M ≤ p) (hs2 : p + 16 ≤ nA) :
    ∃ u, u ≤ 420 ∧ (run Q s detTape u).core.pc = 102 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (run Q s detTape u).core.ptrs 23 = v + 1 ∧ (run Q s detTape u).core.ptrs 24 = p + 16 ∧
      (run Q s detTape u).core.ptrs 26 = b + 1 ∧
      (run Q s detTape u).integerMemory (nA + v) = p ∧
      (∀ o : ℕ, o < 8 → (run Q s detTape u).integerMemory (p + o) = nbEnc M 1 x y o ∧
        (run Q s detTape u).integerMemory (p + o + 8) = nbEnc M 1 x y o + (1 - 1)) ∧
      F11 {20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34} ∅ (fun _z => False)
        (fun z => z = nA + v ∨ (p ≤ z ∧ z < p + 16)) s (run Q s detTape u) := by sorry

end DetANN.Thm11
