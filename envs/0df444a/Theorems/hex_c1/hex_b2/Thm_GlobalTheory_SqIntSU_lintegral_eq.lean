-- Prove2me | Theorems.hex_c1.hex_b2.Thm_GlobalTheory_SqIntSU_lintegral_eq
-- name    : GlobalTheory.SqIntSU.lintegral_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:10.610471+00:00
-- url     : https://prove2.me/theorems/c1b2540c-91a8-5fee-9cb7-eb9e51f71aff
-- title:
--   Sq Int SU: lintegral eq
-- statement:
--   The Sq Int SU construction uses the lintegral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L169-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L169-L187

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special
attribute [local instance] circleHaar_isHaar
attribute [local instance] circleHaar_finite

theorem GlobalTheory.SqIntSU.lintegral_eq (hn : 0 < n) (μ : Measure (SUJ ε)) (hμ : μ.IsHaarMeasure) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ F : UJ ε → ℝ≥0∞, Measurable F →
      (∀ (z : Circle) (g : UJ ε), F (unitScalar ε z * g) = F g) →
      ∫⁻ g, F g ∂(muG ε) = c * ∫⁻ g, F (g : UJ ε) ∂μ := by sorry
