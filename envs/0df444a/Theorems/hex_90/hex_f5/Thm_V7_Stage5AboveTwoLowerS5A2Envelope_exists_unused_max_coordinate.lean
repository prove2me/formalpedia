-- Prove2me | Theorems.hex_90.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_exists_unused_max_coordinate
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.exists_unused_max_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:09:47.027389+00:00
-- url     : https://prove2.me/theorems/90f5b72c-cc3a-5f0c-810d-0971bfc55de7
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: exists unused max coordinate
-- statement:
--   At every chronological stage `t<T`, fewer than `T` previously selected
--   coordinates leave a nonempty legal horizon set; compact finiteness then gives
--   an unused coordinate maximizing the current absolute coordinate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L31-L65
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean#L31-L65

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerS5A2Envelope.exists_unused_max_coordinate {d T t : ℕ} (hTd : T ≤ d) (ht : t < T)
    (sigma : ℕ → Fin d) (q : Point d) :
    ∃ j : Fin d, j.val < T ∧ (∀ s < t, sigma s ≠ j) ∧
      ∀ k : Fin d, k.val < T → (∀ s < t, sigma s ≠ k) →
        |q k| ≤ |q j| := by sorry
