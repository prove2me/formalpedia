-- Prove2me | Theorems.hex_a2.hex_63.Thm_GlobalTheory_EtC_LesFirst_cpull_comp
-- name    : GlobalTheory.EtC.LesFirst.cpull_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:27.144133+00:00
-- url     : https://prove2.me/theorems/a2631205-9e89-54b4-82cf-248987049356
-- title:
--   Les First: cpull comp
-- statement:
--   The Les First construction uses the cpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyLongExactFirstOfInjective.lean#L28-L31

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_64.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainShortExactOfInjectiveTerms
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LesFirst
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.LesFirst.cpull_comp {K L M I : Cx R} (φ : K ⟶ L) (ψ : L ⟶ M) (n : ℤ) (x : CohomologyClass M I n) :
    cpull φ I n (cpull ψ I n x) = cpull (φ ≫ ψ) I n x := by sorry
