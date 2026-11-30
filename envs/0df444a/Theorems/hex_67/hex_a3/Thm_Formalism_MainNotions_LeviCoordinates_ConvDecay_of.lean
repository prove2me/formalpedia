-- Prove2me | Theorems.hex_67.hex_a3.Thm_Formalism_MainNotions_LeviCoordinates_ConvDecay_of
-- name    : Formalism.MainNotions.LeviCoordinates.ConvDecay_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:14.205457+00:00
-- url     : https://prove2.me/theorems/67a37b3e-186c-5832-b383-ee2099f7e527
-- title:
--   Levi Coordinates: Conv Decay of
-- statement:
--   The Levi Coordinates construction uses the Conv Decay of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfTriangleInequality.lean#L71-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfTriangleInequality.lean#L71-L125

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (decExp)

theorem Formalism.MainNotions.LeviCoordinates.ConvDecay_of (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower)
    (hE : X.LowProj) (hh : 0 ≤ X.h) (htri : DistTri) (hφ : PhiIdem X) (hint : Integrable X.φ (X.I.muA X.μf)) :
    ConvDecay X X.qq (X.h / 8) := by sorry
