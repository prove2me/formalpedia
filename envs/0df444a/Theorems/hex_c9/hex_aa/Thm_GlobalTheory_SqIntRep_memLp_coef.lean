-- Prove2me | Theorems.hex_c9.hex_aa.Thm_GlobalTheory_SqIntRep_memLp_coef
-- name    : GlobalTheory.SqIntRep.memLp_coef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:16:34.781126+00:00
-- url     : https://prove2.me/theorems/c9aa0987-0e71-420d-9f41-6e8b4267d7fd
-- title:
--   Sq Int Rep: mem Lp coef
-- statement:
--   The Sq Int Rep construction uses the mem Lp coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SchurOrthogonalitySquareIntegrable.lean#L175-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SchurOrthogonalitySquareIntegrable.lean#L175-L187

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SqIntRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}

theorem GlobalTheory.SqIntRep.memLp_coef [CompleteSpace H] [MeasurableMul G] [MeasurableInv G] [μ.IsMulRightInvariant]
    [μ.IsInvInvariant] (π : G →* (H →L[ℂ] H)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    {v₀ w₀ : H} (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0) (h : MemLp (fun g => ⟪w₀, π g v₀⟫_ℂ) 2 μ) (v w : H) :
    MemLp (fun g => ⟪w, π g v⟫_ℂ) 2 μ := by sorry
