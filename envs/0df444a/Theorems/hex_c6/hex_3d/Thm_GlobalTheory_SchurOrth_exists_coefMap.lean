-- Prove2me | Theorems.hex_c6.hex_3d.Thm_GlobalTheory_SchurOrth_exists_coefMap
-- name    : GlobalTheory.SchurOrth.exists_coefMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:47:41.102136+00:00
-- url     : https://prove2.me/theorems/c63d977e-45db-5de6-82bc-1c92b442e00d
-- title:
--   Schur Orth: exists coef Map
-- statement:
--   The Schur Orth construction uses the exists coef Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SchurOrthogonalityIndefiniteUnitaryGroup.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SchurOrthogonalityIndefiniteUnitaryGroup.lean#L15-L44

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_77.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalarStatement
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SchurOrth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}

theorem GlobalTheory.SchurOrth.exists_coefMap (π : G → (H →L[ℂ] H)) (w : H)
    (h : ∀ v : H, MemLp (fun g => ⟪w, π g v⟫_ℂ) 2 μ) :
    ∃ T : H →L[ℂ] Lp ℂ 2 μ, ∀ v, (T v : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g v⟫_ℂ := by sorry
