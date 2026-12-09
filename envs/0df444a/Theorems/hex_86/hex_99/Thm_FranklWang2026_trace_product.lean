-- Prove2me | Theorems.hex_86.hex_99.Thm_FranklWang2026_trace_product
-- name    : FranklWang2026.trace_product
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:52:43.329843+00:00
-- url     : https://prove2.me/theorems/86997c7f-21ba-5657-aef7-5ba4c6f4ba63
-- title:
--   Inequality (1.1): a family is at most the product of its traces
-- statement:
--   If every member of F lies in Y_1 cup ... cup Y_l then |F| <= prod_i |F|_(Y_i)| (the Y_i need not be disjoint).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Inequality (1.1)

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem trace_product {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ} (Y : Fin ℓ → Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A ⊆ univ.sup Y) :
    F.card ≤ ∏ i, (trace F (Y i)).card := by sorry

end FranklWang2026
