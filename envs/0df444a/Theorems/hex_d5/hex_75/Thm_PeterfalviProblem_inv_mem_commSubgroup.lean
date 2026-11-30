-- Prove2me | Theorems.hex_d5.hex_75.Thm_PeterfalviProblem_inv_mem_commSubgroup
-- name    : PeterfalviProblem.inv_mem_commSubgroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:38:03.193985+00:00
-- url     : https://prove2.me/theorems/d57554e5-89a6-432e-b91b-a9f78af703b4
-- title:
--   Peterfalvi Problem: inv mem comm Subgroup
-- statement:
--   `commSubgroup` is closed under inversion. Applying `s ↦ (sᵉ)⁻¹` three times gives
--   `s ↦ (s^{e³})⁻¹ = s⁻¹`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L204-L221
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L204-L221

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.inv_mem_commSubgroup (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) : s⁻¹ ∈ commSubgroup data e := by sorry
