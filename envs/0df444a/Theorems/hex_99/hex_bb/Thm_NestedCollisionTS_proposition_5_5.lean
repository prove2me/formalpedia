-- Prove2me | Theorems.hex_99.hex_bb.Thm_NestedCollisionTS_proposition_5_5
-- name    : NestedCollisionTS.proposition_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:50.976988+00:00
-- url     : https://prove2.me/theorems/99bb9e5e-7076-5d99-a763-779751f97eaf
-- title:
--   Proposition 5.5 — one CPhO query raises the label-collision amplitude by at most 3√((v−1)/N₀)‖Π_vψ‖ + √((v−1)/N₀)‖Π_{v−1}ψ‖
-- statement:
--   **Proposition 5.5** (arXiv:2602.23763v3, p. 20). For every state $|\psi\rangle$ of $XUWRD$, every local unitary $U$ on $XUWR$ and every $v>0$,
--   $$\|P_v\,\mathsf{CPhO}\,(U\otimes I_D)(I-P)|\psi\rangle\|\le3\sqrt{\tfrac{v-1}{N_0}}\|\Pi_v|\psi\rangle\|+\sqrt{\tfrac{v-1}{N_0}}\|\Pi_{v-1}|\psi\rangle\|.$$
--   Here $N_0=2^{n_0}$ and $P,\Pi_v,P_v$ are the projectors of Definition 5.2 for a label function $\mathsf{Lbl}:[M]\to[N]$ and a target label $y^*$.
--
--   Differences from the source:
--   - encoding: "an arbitrary state |ψ⟩" → an arbitrary vector ψ; reason: the inequality is homogeneous; unit vectors are a special case and the statement for them implies the general one
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Proposition 5.5, p. 20

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Proposition 5.5** (arXiv:2602.23763v3, pp. 20-21). For an arbitrary state `|ψ⟩` in the joint
space `XUWRD` and an arbitrary local unitary `U` on the algorithm space `XUWR`,
`‖P_v · CPhO · (U ⊗ I_D) · (I − P)|ψ⟩‖ ≤ 3 √((v-1)/N₀) ‖Π_v|ψ⟩‖ + √((v-1)/N₀) ‖Π_{v-1}|ψ⟩‖`,
where `N₀ = 2^{n₀}` is the range size of the compressed oracle, `v > 0`, and `P`, `Π_v`, `P_v` are
the projectors of Definition 5.2 for a label function `Lbl : [M] → [N]` and target label `y*`. -/
theorem proposition_5_5 {M N n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] (Lbl : Fin M → Fin N) (ystar : Fin N)
    (ψ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ)
    (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ) (v : ℕ) (hv : 0 < v) :
    vnorm ((pV (W := W) (R := R) Lbl ystar v * cPhO (some : Fin M → Option (Fin M)) * liftA U *
        (1 - pColl Lbl ystar)).mulVec ψ) ≤
      3 * Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) * vnorm ((piV (W := W) (R := R) Lbl ystar v).mulVec ψ) +
        Real.sqrt (((v : ℝ) - 1) / 2 ^ n0) *
          vnorm ((piV (W := W) (R := R) Lbl ystar (v - 1)).mulVec ψ) := by sorry

end NestedCollisionTS
