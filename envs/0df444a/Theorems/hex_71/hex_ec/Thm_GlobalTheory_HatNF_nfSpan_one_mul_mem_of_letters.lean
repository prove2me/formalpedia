-- Prove2me | Theorems.hex_71.hex_ec.Thm_GlobalTheory_HatNF_nfSpan_one_mul_mem_of_letters
-- name    : GlobalTheory.HatNF.nfSpan_one_mul_mem_of_letters
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:20:37.286916+00:00
-- url     : https://prove2.me/theorems/71ec84e6-cf99-58cc-98fb-e6d9a3b0add4
-- title:
--   Hat NF: nf Span one mul mem of letters
-- statement:
--   The Hat NF construction uses the nf Span one mul mem of letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLetterMulBoundedFactorMemNormalFormSpan.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLetterMulBoundedFactorMemNormalFormSpan.lean#L28-L45

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_9f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGeneratorsStatement
import Definitions.hex_08.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsPassGeneratorsStatement
import Definitions.hex_75.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLetterMulBoundedFactorMemNormalFormSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem GlobalTheory.HatNF.nfSpan_one_mul_mem_of_letters (d : Q.NFData P A) (T : Set A) {c : A}
    (hc : ∀ X ∈ T, X * c ∈ nfSpan d T 0 0 1) {x : A} (hx : x ∈ nfSpan d T 0 0 1) :
    x * c ∈ nfSpan d T 0 0 1 := by sorry
