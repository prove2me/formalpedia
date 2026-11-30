-- Prove2me | Theorems.hex_60.hex_1e.Thm_Formalism_MainNotions_S_Gauge_tendsto_ratioAt_of_CV
-- name    : Formalism.MainNotions.S.Gauge.tendsto_ratioAt_of_CV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:59:05.638814+00:00
-- url     : https://prove2.me/theorems/601e25be-ced2-45d5-ac44-f8cdb4ed0b83
-- title:
--   Gauge: tendsto ratio At of CV
-- statement:
--   The Gauge construction uses the tendsto ratio At of CV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L427-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L427-L498

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.tendsto_ratioAt_of_CV {ε : Fin n → Bool} {c : ℝ} (hc : 0 < c)
    (hcv : ∀ (U : Set (EuclideanSpace ℝ (Fin (dimL ε)))) (Θ : EuclideanSpace ℝ (Fin (dimL ε)) → MP n),
      IsOpen U → ContDiffOn ℝ 1 Θ U → Set.InjOn Θ U → (∀ t ∈ U, Formalism.REAL.inUJ ε (Matrix.of (Θ t))) →
      ∀ φ : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable φ →
        ∫⁻ g in {g : Formalism.REAL.UJ ε | (uMat g : MP n) ∈ Θ '' U}, φ g ∂(Formalism.REAL.muG ε) =
          ENNReal.ofReal c * ∫⁻ t in U, φ (toUJ ε (Matrix.of (Θ t))) * ENNReal.ofReal (chartJac Θ t)) :
    Tendsto (ratioAt ε) (𝓝[>] (0 : ℝ)) (𝓝 c) := by sorry
