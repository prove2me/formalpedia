-- Prove2me | Theorems.hex_a8.hex_85.Thm_GlobalTheory_HeckeSplitGen_FinF_exists_finite_part_one_idele_split_congruence_quotient
-- name    : GlobalTheory.HeckeSplitGen.FinF.exists_finite_part_one_idele_split_congruence_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:36:45.029466+00:00
-- url     : https://prove2.me/theorems/a8857fe7-9f3f-5a7e-8415-c98284c6d2f2
-- title:
--   Fin F: exists finite part one idele split congruence quotient
-- statement:
--   The Fin F construction uses the exists finite part one idele split congruence quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L142-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles.lean#L142-L163

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitGen GlobalTheory.HeckeSplitGen.FinF
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}

theorem GlobalTheory.HeckeSplitGen.FinF.exists_finite_part_one_idele_split_congruence_quotient (hσ : IsCMExt F E σ) {N : ℕ} (hN : 0 < N) (x : (AE F E)ˣ) :
    ∃ z : (AE F E)ˣ, finPart F E (z : AE F E) = 1 ∧ x * z⁻¹ ∈ grpHF σ N := by sorry
