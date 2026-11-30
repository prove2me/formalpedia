-- Prove2me | Theorems.hex_8a.hex_46.Thm_GlobalTheory_Amp_FibNf_lintegral_le
-- name    : GlobalTheory.Amp.FibNf.lintegral_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:05:36.61973+00:00
-- url     : https://prove2.me/theorems/8a4696af-6675-53b1-a115-69e0981c634a
-- title:
--   Fib Nf: lintegral le
-- statement:
--   The Fib Nf construction uses the lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L92-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreGramNumberNullAndCutoffIntegralBound.lean#L92-L133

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

theorem GlobalTheory.Amp.FibNf.lintegral_le {k r : ℕ} {β : Fin r → ℕ} (hβ : Monotone β) (φ : Mt k r → ℝ≥0∞)
    (hφ : SubCut (Nset k r) (lebR k r β) φ) (E : Set (Mt k r)) (hE : MeasurableSet E)
    (A : Set (UToff β → ℂ)) (B : Set (PPar k r))
    (h : ∀ x y q, (Matrix.of.symm (uEmb k r (upperIn β x) * (uEmb k r (upperOff β y) * pOf k r q)) : Mt k r) ∈ E →
      y ∈ A ∧ q ∈ B) :
    ∫⁻ n, φ n * E.indicator 1 n ∂(lebN k r) ≤ volume A * volume B := by sorry
