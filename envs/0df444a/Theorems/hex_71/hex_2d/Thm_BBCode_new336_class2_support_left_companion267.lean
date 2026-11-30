-- Prove2me | Theorems.hex_71.hex_2d.Thm_BBCode_new336_class2_support_left_companion267
-- name    : BBCode.new336_class2_support_left_companion267
-- status  : Proved
-- author  : @fizzyinc3
-- created : 2026-10-18T14:41:56.262978+00:00
-- url     : https://prove2.me/theorems/712d80f8-f8ed-4e6e-a39b-770223c6fa8c
-- title:
--   336-qubit class 2: stabilizer extraction, left companion267
-- statement:
--   For the class-2 bivariate-bicycle code on $G=\mathbb Z_2\times\mathbb Z_{84}$ with $A=1+y+xy^5$ and $B=1+y^{20}+y^{46}$, let $v$ have zero $H_X$ syndrome and weight at most ten. Suppose its left coordinate $(0,0)$ is nonzero and at least one of right coordinate $(1,15)$ is nonzero. There is a Z-stabilizer $u$ supported inside $v$ which contains the anchor:
--
--   $$H_Xu=0,\quad u\in\operatorname{row}(H_Z),\quad u_{\rm anchor}=1,\quad\operatorname{supp}(u)\subseteq\operatorname{supp}(v).$$
--
--   This support-extraction statement is a hypothesis used in the small-kernel reduction for this specific code. Its conclusion concerns a stabilizer supported inside the given vector.
-- source:
--   Auxiliary anchored support-extraction case genuinely used in the reduction of existing captain milestone BBCode.new336_class2_params, https://prove2.me/theorems/c1c39db9-186d-4fcc-8fd4-0507b8f1f0d0. Captain citation: Daugherty–Ryan–Ward (2026), Table 3 p.5, Table 9 p.15; the exact external preprint was not independently located. General distance/sector convention: Bravyi et al., https://arxiv.org/html/2308.07915v2#S4, Section 4 Lemma 1.

import Definitions.hex_85.hex_b1.Def_BBCode_Setting
open Matrix

theorem BBCode.new336_class2_support_left_companion267 (v : BBCode.Qubit 2 84 → ZMod 2)
    (hv : BBCode.HX {(0,0),(0,1),(1,5)} {(0,0),(0,20),(0,46)} *ᵥ v = 0)
    (hw : BBCode.weight v ≤ 10)
    (ha : v (Sum.inl (0,0)) ≠ 0)
    (hb : v (Sum.inr (1,15)) ≠ 0) :
    ∃ u : BBCode.Qubit 2 84 → ZMod 2,
      BBCode.HX {(0,0),(0,1),(1,5)} {(0,0),(0,20),(0,46)} *ᵥ u = 0 ∧
      u ∈ BBCode.rowSpace (BBCode.HZ {(0,0),(0,1),(1,5)} {(0,0),(0,20),(0,46)}) ∧
      u (Sum.inl (0,0)) ≠ 0 ∧ ∀ p, u p ≠ 0 → v p ≠ 0 := by sorry
