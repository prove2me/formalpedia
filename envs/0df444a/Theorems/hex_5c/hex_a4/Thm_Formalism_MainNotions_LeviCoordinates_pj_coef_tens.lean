-- Prove2me | Theorems.hex_5c.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_pj_coef_tens
-- name    : Formalism.MainNotions.LeviCoordinates.pj_coef_tens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:23.409247+00:00
-- url     : https://prove2.me/theorems/5ca43cdf-a51e-57c9-ad25-bb2ee39ba610
-- title:
--   Levi Coordinates: pj coef tens
-- statement:
--   The Levi Coordinates construction uses the pj coef tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjFdegAllPos.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjFdegAllPos.lean#L45-L48

import Definitions.hex_1f.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.pj_coef_tens (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (g : X.I.Ginf) :
    ⟪X.tens X.w, X.σs g (X.tens X.w)⟫_ℂ = ∏ v, coefOn (X.σ v) (X.w v) (X.w v) (g v) := by sorry
