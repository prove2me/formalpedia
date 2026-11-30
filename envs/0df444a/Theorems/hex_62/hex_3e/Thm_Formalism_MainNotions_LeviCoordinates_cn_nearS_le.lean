-- Prove2me | Theorems.hex_62.hex_3e.Thm_Formalism_MainNotions_LeviCoordinates_cn_nearS_le
-- name    : Formalism.MainNotions.LeviCoordinates.cn_nearS_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:14.000924+00:00
-- url     : https://prove2.me/theorems/623e1063-3e44-571f-b3c7-661bf0cea948
-- title:
--   Levi Coordinates: cn near S le
-- statement:
--   The Levi Coordinates construction uses the cn near S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L80-L107

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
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
open Classical

theorem Formalism.MainNotions.LeviCoordinates.cn_nearS_le (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (εN : ℝ) (x : X.I.GA) (N : ℝ)
    (hN : ∀ T : Finset X.I.GFset,
      (∀ γ ∈ T, (γ ≠ X.one' ∧ ∀ v, X.dist x γ v ≤ εN) ∧ X.φ (x⁻¹ * (γ : X.I.GA) * x) ≠ 0) → (T.card : ℝ) ≤ N) :
    X.nearS εN x ≤ ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re) * ENNReal.ofReal N := by sorry
