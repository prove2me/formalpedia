-- Prove2me | Theorems.hex_c4.hex_8e.Thm_GlobalTheory_Amp_StabHaar_le_of_conj
-- name    : GlobalTheory.Amp.StabHaar.le_of_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:19:11.125494+00:00
-- url     : https://prove2.me/theorems/c48ef517-e969-59d2-8e01-af05812a9248
-- title:
--   Stab Haar: le of conj
-- statement:
--   The Stab Haar construction uses the le of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L668-L705
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerDilationWeightsDualIsotropicVector.lean#L668-L705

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

theorem GlobalTheory.Amp.StabHaar.le_of_conj (j : ℕ) {β : Fin r → ℕ} {n : Mat k r} (hn : n ∈ Nset k r) (ν : Measure (Mt k r))
    (hG : IsClosedSub k r (Set.range (rEl k r j β))) (hν : IsHaarOn (Set.range (rEl k r j β)) ν) (s s' : ℝ≥0∞)
    (h : (s • ν).map (conjM n) = s' • ν) : s ≤ s' := by sorry
