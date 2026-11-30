-- Prove2me | Theorems.hex_aa.hex_6d.Thm_GlobalTheory_SatForm_one_tmul_mem_span_iff
-- name    : GlobalTheory.SatForm.one_tmul_mem_span_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:38.393163+00:00
-- url     : https://prove2.me/theorems/aa6d7164-9b4f-54fe-b1b6-cc572fe883a9
-- title:
--   Sat Form: one tmul mem span iff
-- statement:
--   The Sat Form construction uses the one tmul mem span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L61-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L61-L101

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]

theorem GlobalTheory.SatForm.one_tmul_mem_span_iff (W : Submodule O M)
    (hW : ∀ (c : O) (x : M), c ≠ 0 → c • x ∈ W → x ∈ W) (y : M) :
    (1 : C) ⊗ₜ[O] y ∈ Submodule.span C (TensorProduct.mk O C M 1 '' W) ↔ y ∈ W := by sorry
