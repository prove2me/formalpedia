-- Prove2me | Theorems.hex_50.hex_2e.Thm_GlobalTheory_TotalFamilyRep_exists_isometry
-- name    : GlobalTheory.TotalFamilyRep.exists_isometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:27:12.712808+00:00
-- url     : https://prove2.me/theorems/502ee382-399e-5f17-9835-975a1eae64cc
-- title:
--   Total Family Rep: exists isometry
-- statement:
--   The Total Family Rep construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryRepOfActionOnTotalFamily.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryRepOfActionOnTotalFamily.lean#L18-L32

import Mathlib
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_3d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRepOfActionOnTotalFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TotalFamilyRep
variable {S H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.TotalFamilyRep.exists_isometry [CompleteSpace H] (E F : S → H) (hE : Dense (Submodule.span ℂ (Set.range E) : Set H))
    (h : ∀ p q, inner ℂ (F p) (F q) = inner ℂ (E p) (E q)) :
    ∃ T : H →L[ℂ] H, (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ p, T (E p) = F p := by sorry
