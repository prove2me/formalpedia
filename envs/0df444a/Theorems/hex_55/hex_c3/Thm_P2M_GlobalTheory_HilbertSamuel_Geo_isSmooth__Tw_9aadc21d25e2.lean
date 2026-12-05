-- Prove2me | Theorems.hex_55.hex_c3.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isSmooth__Tw_9aadc21d25e2
-- name    : P2M_GlobalTheory_HilbertSamuel_Geo_isSmooth__Tw_9aadc21d25e2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:29.901484+00:00
-- url     : https://prove2.me/theorems/55c30ace-f008-5eb5-9d55-4a3b265c14a3
-- title:
--   P2 M Global Theory Hilbert Samuel Geo is Smooth  Tw 9aadc21d25e2: P2 M Global Theory Hilbert Samuel Geo is Smooth  Tw 9aadc21d25e2
-- statement:
--   The P2 M Global Theory Hilbert Samuel Geo is Smooth  Tw 9aadc21d25e2 construction uses the P2 M Global Theory Hilbert Samuel Geo is Smooth  Tw 9aadc21d25e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasBoundedPolesGlobalData.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasBoundedPolesGlobalData.lean#L176-L177

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
open GlobalTheory GlobalTheory.HilbertSamuel
open GlobalTheory.Adelic
open GlobalTheory.HilbertSamuel.Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F)

theorem P2M_GlobalTheory_HilbertSamuel_Geo_isSmooth__Tw_9aadc21d25e2 (m : ℤ) {σ : F →+* ℂ} (R : AnRead G.str σ G.D) : (G.φTw m σ).IsSmooth R := by sorry

alias «GlobalTheory».«HilbertSamuel».«Geo».«isSmooth_φTw» := P2M_GlobalTheory_HilbertSamuel_Geo_isSmooth__Tw_9aadc21d25e2
