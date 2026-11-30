-- Prove2me | Theorems.hex_84.hex_71.Thm_GlobalTheory_HatNF_LetterEntries_bounded_mul_mem
-- name    : GlobalTheory.HatNF.LetterEntries.bounded_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:44.899682+00:00
-- url     : https://prove2.me/theorems/84711e87-4d05-5dd1-8322-a1979f8bfda8
-- title:
--   Letter Entries: bounded mul mem
-- statement:
--   The Letter Entries construction uses the bounded mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LetterColMemNormalFormProductSpan.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LetterColMemNormalFormProductSpan.lean#L33-L38

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactorsStatement
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpanStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordMDecompositionSelfAdjointStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LetterColMemNormalFormProductSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.LetterEntries
open Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
omit [StarModule ℂ A]

theorem GlobalTheory.HatNF.LetterEntries.bounded_mul_mem (d : Q.NFData P A) {T : Set A} {E b X : A} (hE : E ∈ nfSpan d ∅ 0 0 0) (hb : b ∈ bmon d)
    (hX : X ∈ T) : E * (b * d.L.Di * X) ∈ nfSpan d T 1 0 1 := by sorry
