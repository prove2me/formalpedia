-- Prove2me | Theorems.hex_a1.hex_ec.Thm_GlobalTheory_Amp_FibNf_vol_bound
-- name    : GlobalTheory.Amp.FibNf.vol_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:05:37.933841+00:00
-- url     : https://prove2.me/theorems/a1ec6873-4b72-5316-abf9-22d3bb861a27
-- title:
--   Fib Nf: vol bound
-- statement:
--   The Fib Nf construction uses the vol bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L166-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L166-L189

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_0c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjectionStatement
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffBlockEntriesBoundedNormalFormPairOfFlagsStatement
import Definitions.hex_1d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RadicalCoordinatesBoundedMajorantLengthsStatement
import Definitions.hex_aa.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeGramConditionCodimTwoThreeStatement
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThreeBoxesVolumeProductLeExplicitPowerStatement
import Definitions.hex_6f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerNormalFormBlockUnitriangularStatement
import Definitions.hex_96.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreGramNumberNullAndCutoffIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.FibNf

theorem GlobalTheory.Amp.FibNf.vol_bound {k r : ℕ} (β : Fin r → ℕ) {R₀ De y : ℝ} (hr : 1 ≤ r) (hR : 1 ≤ R₀) (h1De : 1 ≤ De) (hy : 0 < y)
    (S : Set (Fin r → Fin (k + 1) → ℂ))
    (hS : volume S ≤ ENNReal.ofReal ((Real.pi * (r * R₀ ^ (2 * r - 1) * De) ^ 2) ^ (3 * r) * 4 *
      (r * R₀ ^ (2 * r - 1) * De) ^ (2 * r ^ 2 + 2 * r) * Real.pi ^ (r ^ 2) *
      (Real.pi * Real.exp 1 / ((k - 2 - r : ℕ) : ℝ)) ^ (r * (k - 2 - r)) * (2 * y) ^ (2 * (k - 2 - r)))) :
    volume {y : UToff β → ℂ | ∀ p, ‖y p‖ ≤ R₀ ^ (2 * r) * De} *
      (volume : Measure (PPar k r)) (S ×ˢ ({s : UT r → ℂ | ∀ p, ‖s p‖ ≤ r * R₀ ^ (4 * r - 2) * De ^ 2} ×ˢ
          {t : Fin r → ℝ | ∀ p, |t p| ≤ r * R₀ ^ (4 * r - 2) * De ^ 2})) ≤ ENNReal.ofReal (fibVol k r R₀ De y) := by sorry
