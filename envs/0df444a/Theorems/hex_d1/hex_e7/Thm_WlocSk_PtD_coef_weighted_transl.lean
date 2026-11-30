-- Prove2me | Theorems.hex_d1.hex_e7.Thm_WlocSk_PtD_coef_weighted_transl
-- name    : WlocSk.PtD.coef_weighted_transl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:22.531132+00:00
-- url     : https://prove2.me/theorems/d1e760d6-0d98-560e-a803-ffe236632e79
-- title:
--   Pt D: coef weighted transl
-- statement:
--   The Pt D construction uses the coef weighted transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L180-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L180-L202

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)}

theorem WlocSk.PtD.coef_weighted_transl (hσ : IsURepOn (Gr k r) σ) {μ : Measure (Mt k r)}
    (hconc : μ {x | Matrix.of x ∉ Gr k r} = 0) (hinv : ∀ s ∈ Gr k r, μ.map (lmulM s) = μ)
    (w : H) {x₀ : Mat k r} (hx₀ : x₀ ∈ Gr k r) :
    ∫⁻ g, ‖⟪σ x₀ w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ ≤
      ENNReal.ofReal (opn x₀ ^ N1H k r) *
        ∫⁻ g, ‖⟪w, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ := by sorry
