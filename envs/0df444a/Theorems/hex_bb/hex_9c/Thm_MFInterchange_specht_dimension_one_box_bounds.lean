-- Prove2me | Theorems.hex_bb.hex_9c.Thm_MFInterchange_specht_dimension_one_box_bounds
-- name    : MFInterchange.specht_dimension_one_box_bounds
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:12:17.388793+00:00
-- url     : https://prove2.me/theorems/bb9c9462-4624-5542-a9bf-46ce2d7176d8
-- title:
--   Two-sided one-box dimension bounds for the physical Specht modules
-- statement:
--   For a Young diagram λ of n>0 boxes and height at most d, and a diagram ν obtained by deleting one box, the dimensions of the two physical Specht modules satisfy dim Wν ≤ dim Wλ and dim Wλ ≤ n dim Wν.
-- source:
--   On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥ 3, arXiv:2610.01987v2, proof of Lemma D.5. The two one-box Specht-dimension inequalities in multiplication form.

import Definitions.hex_e3.hex_30.Def_MFInterchange_Model

namespace MFInterchange

theorem specht_dimension_one_box_bounds {d n : ℕ} (hn : 0 < n) (nu : Omega d (n-1)) (lam : Omega d n) (h : IsRemoval nu lam) :
    dimW nu ≤ dimW lam ∧ dimW lam ≤ n * dimW nu := by sorry

end MFInterchange
