-- Prove2me | Theorems.hex_b3.hex_27.Thm_two_components_structure
-- name    : two_components_structure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:53.335253+00:00
-- url     : https://prove2.me/theorems/b32767cf-2e5b-46da-90e8-b7f5576d7230
-- title:
--   two components structure: two components structure
-- statement:
--   **Two-component structure.** A disconnected overlap of a chart with target `Ioo 0 1`
--   and a connected-source chart has exactly two components: one whose image is a lower
--   end-segment `Ioo 0 r` and one whose image is an upper end-segment `Ioo p 1`, with
--   `r ≤ p`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L220-L353
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L220-L353

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem two_components_structure [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    (hat : a.target = Ioo 0 1)
    (hb : IsConnected b.source)
    (_hab : (a.source \ b.source).Nonempty)
    (hba : (b.source \ a.source).Nonempty)
    (hne : (a.source ∩ b.source).Nonempty)
    (hdisc : ¬ IsConnected (a.source ∩ b.source)) :
    ∃ (W₀ W₁ : Set M) (r p : NNReal),
      a.source ∩ b.source = W₀ ∪ W₁ ∧
      (∀ z ∈ W₀, connectedComponentIn (a.source ∩ b.source) z = W₀) ∧
      (∀ z ∈ W₁, connectedComponentIn (a.source ∩ b.source) z = W₁) ∧
      Disjoint W₀ W₁ ∧
      a '' W₀ = Ioo 0 r ∧ a '' W₁ = Ioo p 1 ∧
      0 < r ∧ r ≤ p ∧ p < 1 := by sorry
