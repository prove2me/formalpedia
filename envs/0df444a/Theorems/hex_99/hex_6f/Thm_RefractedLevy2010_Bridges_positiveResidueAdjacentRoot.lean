-- Prove2me | Theorems.hex_99.hex_6f.Thm_RefractedLevy2010_Bridges_positiveResidueAdjacentRoot
-- name    : RefractedLevy2010.Bridges.positiveResidueAdjacentRoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:59.418573+00:00
-- url     : https://prove2.me/theorems/996f313b-512a-5eb5-bb9f-3cb98a790104
-- title:
--   Each adjacent positive-residue pole gap has a unique root
-- statement:
--   Each adjacent positive-residue pole gap has a unique root.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Finset Filter
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.positiveResidueAdjacentRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (ha : Function.Injective a) (hb : ∀ i, 0 < b i) (c : ℝ)
    (l r : ι) (hlr : a l < a r) (hGap : ∀ i, a i ≤ a l ∨ a r ≤ a i) :
    let F (t : ℝ) := c - ∑ i,b i/(t-a i)
    ∃! t : ℝ, t ∈ Ioo (a l) (a r) ∧ F t = 0  := by sorry
