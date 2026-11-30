-- Prove2me | Theorems.hex_c7.hex_03.Thm_GlobalTheory_T_exists_residue_annihilator_of_not_standard_column_form_alt
-- name    : GlobalTheory.T.exists_residue_annihilator_of_not_standard_column_form_alt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:04.616223+00:00
-- url     : https://prove2.me/theorems/c7036408-6a67-59bd-b436-8b0081e35b6e
-- title:
--   T: exists residue annihilator of not standard column form alt
-- statement:
--   The T construction uses the exists residue annihilator of not standard column form alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsResidueAnnihilatorOfNotStandardColumnFormAStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsResidueAnnihilatorOfNotStandardColumnFormAStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueAnnihilatorOfNotStandardColumnFormA
import Mathlib
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueAnnihilatorOfNotStandardColumnFormAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_residue_annihilator_of_not_standard_column_form_alt : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (r t : ℕ) (ϖ : O), Irreducible ϖ → ∀ x : Matrix (Fin r ⊕ Fin t) (Fin r) O, (¬ ∃ (g : GL (Fin r) K) (z : Matrix (Fin r ⊕ Fin t) (Fin r) O), x.map (algebraMap O K) * (g : Matrix (Fin r) (Fin r) K) = ((Matrix.fromRows (1 : Matrix (Fin r) (Fin r) O) (0 : Matrix (Fin t) (Fin r) O)) + ϖ • z).map (algebraMap O K)) → ∃ a : Fin r → IsLocalRing.ResidueField O, a ≠ 0 ∧ ∀ u : Fin r ⊕ Fin t → O, (fun i => algebraMap O K (u i)) ∈ Submodule.span K (Set.range fun j => fun i => algebraMap O K (x i j)) → (∀ i, IsLocalRing.residue O (u (Sum.inr i)) = 0) → a ⬝ᵥ (fun i => IsLocalRing.residue O (u (Sum.inl i))) = 0 := by sorry
