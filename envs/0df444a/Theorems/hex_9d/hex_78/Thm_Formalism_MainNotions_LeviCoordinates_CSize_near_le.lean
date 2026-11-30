-- Prove2me | Theorems.hex_9d.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_CSize_near_le
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.near_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:15.409142+00:00
-- url     : https://prove2.me/theorems/9d78a9b0-cd11-53eb-b9a6-d71ac53b8d2f
-- title:
--   CSize: near le
-- statement:
--   The CSize construction uses the near le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L165-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L165-L215

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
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
open Formalism.MainNotions.LeviCoordinates.CSize
variable {X : CData} (S : CSize X)

theorem Formalism.MainNotions.LeviCoordinates.CSize.near_le (hS : S.Strata) (hD : S.Density) {εN δ : ℝ} (hN : S.NearCount εN δ) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    {C₁ : ℝ} (h0 : 0 < cn_tauS X C₁) (hts : cn_tauS X C₁ ≤ 1 / 2) (hn : 2 * X.qq + 1 ≤ X.I.n) (hδ : 0 ≤ δ)
    (hsm : δ * X.qq * X.I.n * X.I.f ≤ 1 / 100) :
    ∫⁻ x in S.Mod C₁, X.nearS εN x ∂X.μ ≤
      ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J,
        ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re) * (ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) *
          (2 * ENNReal.ofReal (∏ a, (2 * (X.I.f : ℝ) * c.blocksFun a * Real.log (1 / (2 * cn_tauS X C₁)))))) := by sorry
