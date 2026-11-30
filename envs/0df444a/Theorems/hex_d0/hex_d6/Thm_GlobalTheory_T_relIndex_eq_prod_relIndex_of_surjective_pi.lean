-- Prove2me | Theorems.hex_d0.hex_d6.Thm_GlobalTheory_T_relIndex_eq_prod_relIndex_of_surjective_pi
-- name    : GlobalTheory.T.relIndex_eq_prod_relIndex_of_surjective_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:59.300733+00:00
-- url     : https://prove2.me/theorems/d0d625ff-add0-5c72-af40-a8911a38edac
-- title:
--   T: rel Index eq prod rel Index of surjective pi
-- statement:
--   The T construction uses the rel Index eq prod rel Index of surjective pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexPreimagePiEqProdStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexPreimagePiEqProdStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexPreimagePiEqProd
import Mathlib
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexPreimagePiEqProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_eq_prod_relIndex_of_surjective_pi : ∀ {G : Type} [Group G] {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)] (φ : G →* ((i : Fin r) → H i)) (U U' : Subgroup G) (K J : (i : Fin r) → Subgroup (H i)), (∀ i, J i ≤ K i) → (∀ g ∈ U, ∀ i, φ g i ∈ K i) → (∀ x : (i : Fin r) → H i, (∀ i, x i ∈ K i) → ∃ g ∈ U, φ g = x) → (∀ g, g ∈ U' ↔ g ∈ U ∧ ∀ i, φ g i ∈ J i) → U'.relIndex U = ∏ i, (J i).relIndex (K i) := by sorry
