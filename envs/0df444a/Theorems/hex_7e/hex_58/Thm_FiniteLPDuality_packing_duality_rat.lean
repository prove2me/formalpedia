-- Prove2me | Theorems.hex_7e.hex_58.Thm_FiniteLPDuality_packing_duality_rat
-- name    : FiniteLPDuality.packing_duality_rat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:00:47.140651+00:00
-- url     : https://prove2.me/theorems/7e582c6f-b505-42ae-9ccc-42062cc7af16
-- title:
--   Finite LPDuality: packing duality rat
-- statement:
--   The Finite LPDuality construction uses the packing duality rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L204-L209
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L204-L209

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality

theorem FiniteLPDuality.packing_duality_rat {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (A : I → E → ℚ) (g : I → ℚ) (hA : ∀ i e, 0 ≤ A i e) (hcover : ∀ i, ∃ e, 1 ≤ A i e) :
    ∃ (w : I → ℚ) (p : E → ℚ), (∀ i, 0 ≤ w i) ∧ (∀ e, ∑ i, A i e * w i ≤ 1) ∧
      (∀ e, 0 ≤ p e) ∧ (∀ i, g i ≤ ∑ e, A i e * p e) ∧ ∑ i, g i * w i = ∑ e, p e := by sorry
