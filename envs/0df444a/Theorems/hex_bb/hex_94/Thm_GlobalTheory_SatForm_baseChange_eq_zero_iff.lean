-- Prove2me | Theorems.hex_bb.hex_94.Thm_GlobalTheory_SatForm_baseChange_eq_zero_iff
-- name    : GlobalTheory.SatForm.baseChange_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:38.34881+00:00
-- url     : https://prove2.me/theorems/bb9460a9-0602-5563-bef1-4fdfd505698d
-- title:
--   Sat Form: base Change eq zero iff
-- statement:
--   The Sat Form construction uses the base Change eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L54-L59

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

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

theorem GlobalTheory.SatForm.baseChange_eq_zero_iff (L : M →ₗ[O] N)
    (hN : ∀ (c : O) (n : N), c ≠ 0 → c • n = 0 → n = 0) (z : C ⊗[O] M) {s : O} {m : M}
    (hs : s ≠ 0) (h : s • z = (1 : C) ⊗ₜ m) : L.baseChange C z = 0 ↔ L m = 0 := by sorry
