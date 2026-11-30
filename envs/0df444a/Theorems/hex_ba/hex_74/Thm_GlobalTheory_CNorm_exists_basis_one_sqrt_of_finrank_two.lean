-- Prove2me | Theorems.hex_ba.hex_74.Thm_GlobalTheory_CNorm_exists_basis_one_sqrt_of_finrank_two
-- name    : GlobalTheory.CNorm.exists_basis_one_sqrt_of_finrank_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:55.727592+00:00
-- url     : https://prove2.me/theorems/ba7429d8-0de3-43d4-bbb9-a70b7c5bb60c
-- title:
--   CNorm: exists basis one sqrt of finrank two
-- statement:
--   The CNorm construction uses the exists basis one sqrt of finrank two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwo.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwo.lean#L9-L41

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_84.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_basis_one_sqrt_of_finrank_two {F E : Type} [Field F] [CharZero F] [Field E]
    [Algebra F E] (h : Module.finrank F E = 2) :
    ∃ (e : Module.Basis (Fin 2) F E) (δ : F), δ ≠ 0 ∧ e 0 = 1 ∧ e 1 * e 1 = algebraMap F E δ := by sorry
