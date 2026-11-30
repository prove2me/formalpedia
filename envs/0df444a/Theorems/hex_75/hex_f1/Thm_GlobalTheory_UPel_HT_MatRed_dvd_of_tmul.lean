-- Prove2me | Theorems.hex_75.hex_f1.Thm_GlobalTheory_UPel_HT_MatRed_dvd_of_tmul
-- name    : GlobalTheory.UPel.HT.MatRed.dvd_of_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:38.400127+00:00
-- url     : https://prove2.me/theorems/75f1caa7-ba7c-5d9a-b9de-dc26df552642
-- title:
--   Mat Red: dvd of tmul
-- statement:
--   The Mat Red construction uses the dvd of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderSurjectsMatrixAlgebraModPrimePower.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderSurjectsMatrixAlgebraModPrimePower.lean#L29-L51

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_ea.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderSurjectsMatrixAlgebraModPrimePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.MatRed

theorem GlobalTheory.UPel.HT.MatRed.dvd_of_tmul {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (r : ℕ) (u : M) (z : M ⊗[ℤ] ℤ_[p]) (h : u ⊗ₜ (1 : ℤ_[p]) = (p ^ r) • z) :
    ∃ v : M, u = (p ^ r) • v := by sorry
