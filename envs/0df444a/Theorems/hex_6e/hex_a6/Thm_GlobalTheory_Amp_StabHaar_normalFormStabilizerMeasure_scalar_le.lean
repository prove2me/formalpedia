-- Prove2me | Theorems.hex_6e.hex_a6.Thm_GlobalTheory_Amp_StabHaar_normalFormStabilizerMeasure_scalar_le
-- name    : GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_scalar_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:18:48.485855+00:00
-- url     : https://prove2.me/theorems/6ea68a14-e63a-5a4a-bdd3-54be275c1cf3
-- title:
--   Stab Haar: normal Form Stabilizer Measure scalar le
-- statement:
--   The Stab Haar construction uses the normal Form Stabilizer Measure scalar le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L724-L758
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L724-L758

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}

theorem GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_scalar_le {j : ℕ} (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) (s s' : ℝ) (μ : Measure (Mt k r))
    (h : IsNormalFormStabilizerMeasure k r hj z z' γ s μ) (h' : IsNormalFormStabilizerMeasure k r hj z z' γ s' μ) : ENNReal.ofReal s ≤ ENNReal.ofReal s' := by sorry
