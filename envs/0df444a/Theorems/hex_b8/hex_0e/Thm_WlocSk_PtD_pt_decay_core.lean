-- Prove2me | Theorems.hex_b8.hex_0e.Thm_WlocSk_PtD_pt_decay_core
-- name    : WlocSk.PtD.pt_decay_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:22:06.157322+00:00
-- url     : https://prove2.me/theorems/b80e0861-77ba-588b-8163-cf5d48125775
-- title:
--   Pt D: pt decay core
-- statement:
--   The Pt D construction uses the pt decay core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L224-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L224-L284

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

theorem WlocSk.PtD.pt_decay_core (hσ : IsURepOn (Gr k r) σ) {μ : Measure (Mt k r)}
    (hinv : ∀ s ∈ Gr k r, μ.map (lmulM s) = μ) {w : H}
    {α : Mat k r → ℂ} {Ω : Set (Mat k r)} {a : ℝ} (hΩ : IsCompact Ω) (hΩG : Ω ⊆ Gr k r)
    (hsupp : ∀ y, α y ≠ 0 → y ∈ Ω) (hbd : ∀ y, ‖α y‖ ≤ a)
    (hint : Integrable (fun g : Mt k r => α (Matrix.of g) • σ (Matrix.of g) w) μ)
    (hrep : ∫ g, α (Matrix.of g) • σ (Matrix.of g) w ∂μ = w) (u : H) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ y ∈ Gr k r,
      ‖⟪u, σ y w⟫_ℂ‖ₑ * ENNReal.ofReal (opn y ^ N1H k r) ≤
        K * ∫⁻ g, ‖⟪u, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ := by sorry
