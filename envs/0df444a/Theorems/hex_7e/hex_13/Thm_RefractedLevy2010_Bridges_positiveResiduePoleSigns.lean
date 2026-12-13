-- Prove2me | Theorems.hex_7e.hex_13.Thm_RefractedLevy2010_Bridges_positiveResiduePoleSigns
-- name    : RefractedLevy2010.Bridges.positiveResiduePoleSigns
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:59.188052+00:00
-- url     : https://prove2.me/theorems/7e134dda-3411-5d31-a7e9-42822efba888
-- title:
--   Positive residues yield the opposite endpoint signs in a pole gap
-- statement:
--   Positive residues yield the opposite endpoint signs in a pole gap.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.positiveResiduePoleSigns {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (ha : Function.Injective a) (hb : ∀ i, 0 < b i)
    (c : ℝ) (i : ι) (d : ℝ) (hd : 0 < d) :
    let F (t : ℝ) := c-∑ j,b j/(t-a j)
    (∃ t ∈ Ioo (a i-d) (a i), 0 < F t) ∧
      ∃ t ∈ Ioo (a i) (a i+d), F t < 0  := by sorry
