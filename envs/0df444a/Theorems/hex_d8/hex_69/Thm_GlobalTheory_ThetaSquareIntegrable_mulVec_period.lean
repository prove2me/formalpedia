-- Prove2me | Theorems.hex_d8.hex_69.Thm_GlobalTheory_ThetaSquareIntegrable_mulVec_period
-- name    : GlobalTheory.ThetaSquareIntegrable.mulVec_period
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:32:30.390753+00:00
-- url     : https://prove2.me/theorems/d86940d3-f737-5c4b-8cbc-141ee2a72f7e
-- title:
--   Theta Square Integrable: mul Vec period
-- statement:
--   The Theta Square Integrable construction uses the mul Vec period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2OfAnalyticGenerator.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaL2OfAnalyticGenerator.lean#L39-L68

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open GlobalTheory GlobalTheory.ThetaSquareIntegrable

theorem GlobalTheory.ThetaSquareIntegrable.mulVec_period {g : ℕ} {La : Type} [AddCommGroup La] (P : La →+ (Fin g → ℂ))
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (h τ : Matrix (Fin g) (Fin g) ℂ)
    (per : ∀ k, h *ᵥ (P (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      h *ᵥ (P (bas (Pi.single (.inr k) 1))) = τ *ᵥ (Pi.single k 1)) (u : Fin g ⊕ Fin g → ℤ) :
    h *ᵥ P (bas u) = (fun i => (u (.inl i) : ℂ)) + τ *ᵥ (fun i => (u (.inr i) : ℂ)) := by sorry
