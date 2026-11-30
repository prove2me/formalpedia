-- Prove2me | Theorems.hex_ad.hex_6e.Thm_Formalism_DworkPowerSeriesWeights_ExponentialDerivativeInverse_congW_mul
-- name    : Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse.congW_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:52:02.108447+00:00
-- url     : https://prove2.me/theorems/ad6e953b-97f0-42ff-a469-8ccad83265c6
-- title:
--   Exponential Derivative Inverse: cong W mul
-- statement:
--   The Exponential Derivative Inverse construction uses the cong W mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ExistsNeZeroOfFinsumNeZero.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ExistsNeZeroOfFinsumNeZero.lean#L193-L201

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_90.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HomWProd
import Definitions.hex_3c.hex_a2.Def_Formalism_GaussJetBounds_GaussJetProofs_ExistsNeZeroOfFinsumNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v w
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse
variable {K : Type u} [NormedField K] {ι : Type v}
variable {w : ι → ℤ}
variable {N : ℤ}

theorem Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse.congW_mul {f g : MvPowerSeries ι K} (hf : CongW N w f) (hg : CongW N w g) :
    CongW N w (f * g) := by sorry
