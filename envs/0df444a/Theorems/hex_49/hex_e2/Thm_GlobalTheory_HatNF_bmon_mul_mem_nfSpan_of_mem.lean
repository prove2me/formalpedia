-- Prove2me | Theorems.hex_49.hex_e2.Thm_GlobalTheory_HatNF_bmon_mul_mem_nfSpan_of_mem
-- name    : GlobalTheory.HatNF.bmon_mul_mem_nfSpan_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:51.602481+00:00
-- url     : https://prove2.me/theorems/49e2f253-47bb-53b8-bbb1-f4946c2f77b7
-- title:
--   Hat NF: bmon mul mem nf Span of mem
-- statement:
--   The Hat NF construction uses the bmon mul mem nf Span of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLetterMulBoundedFactorMemNormalFormSpan.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLetterMulBoundedFactorMemNormalFormSpan.lean#L14-L26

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

theorem GlobalTheory.HatNF.bmon_mul_mem_nfSpan_of_mem (d : Q.NFData P A) (T : Set A) (i j n : ℕ) {c : A} (hc : c ∈ bmon d)
    {x : A} (hx : x ∈ nfSpan d T i j n) : c * x ∈ nfSpan d T i j n := by sorry
