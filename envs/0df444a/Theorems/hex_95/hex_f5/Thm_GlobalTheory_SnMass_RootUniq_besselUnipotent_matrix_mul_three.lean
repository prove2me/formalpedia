-- Prove2me | Theorems.hex_95.hex_f5.Thm_GlobalTheory_SnMass_RootUniq_besselUnipotent_matrix_mul_three
-- name    : GlobalTheory.SnMass.RootUniq.besselUnipotent_matrix_mul_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:32.733299+00:00
-- url     : https://prove2.me/theorems/95f5c628-5dd2-5406-8212-02712c1eb6f1
-- title:
--   Root Uniq: bessel Unipotent matrix mul three
-- statement:
--   The Root Uniq construction uses the bessel Unipotent matrix mul three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L253-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L253-L263

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}

theorem GlobalTheory.SnMass.RootUniq.besselUnipotent_matrix_mul_three {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {a x b : Mat k r} (ha : a ∈ Nset k r)
    (hx : x ∈ Nset k r) (hb : b ∈ Nset k r) (c d : Fin (r + 1)) (hc : c < d) :
    Uof k r z (a * x * b) c d = (Uof k r z a * Uof k r z x * Uof k r z b) c d := by sorry
