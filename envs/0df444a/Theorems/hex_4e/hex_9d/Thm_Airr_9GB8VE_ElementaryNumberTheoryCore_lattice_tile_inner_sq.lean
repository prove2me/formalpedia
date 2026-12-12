-- Prove2me | Theorems.hex_4e.hex_9d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_lattice_tile_inner_sq
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_inner_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:44.715306+00:00
-- url     : https://prove2.me/theorems/4e9d39cc-8a8f-5779-b890-e828306d303b
-- title:
--   Lattice tile inner sq: Theorem D9 (Gauss Circle Inner Unit-Tile Enclosure, Exact Scaled-Integer Form):
-- statement:
--   Theorem D9 (Gauss Circle Inner Unit-Tile Enclosure, Exact Scaled-Integer Form):
--       If `(x/q, y/q)` lies inside the inner disk `x^2 + y^2 ≤ R2_in * q^2` where
--       `0 ≤ 2 R2 - 2 R2_in - 1` and `8 R2_in ≤ (2 R2 - 2 R2_in - 1)^2`
--       (equivalently `√R2_in ≤ √R2 - 1/√2`), and `(a, b) ∈ Z^2` is its nearest lattice center
--       (`|2aq - 2x| ≤ q`, `|2bq - 2y| ≤ q`), then `a^2 + b^2 ≤ R2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_inner_sq` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2721-L2835

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_inner_sq (a b x y q R2 R2_in : Int) (hq : 0 < q) (hR_in : 0 ≤ R2_in)
    (hin : x * x + y * y ≤ R2_in * (q * q))
    (hgap : 0 ≤ 2 * R2 - 2 * R2_in - 1)
    (hsq : 8 * R2_in ≤ (2 * R2 - 2 * R2_in - 1) * (2 * R2 - 2 * R2_in - 1))
    (hx : -(q) ≤ 2 * a * q - 2 * x ∧ 2 * a * q - 2 * x ≤ q)
    (hy : -(q) ≤ 2 * b * q - 2 * y ∧ 2 * b * q - 2 * y ≤ q) :
    a * a + b * b ≤ R2 := by sorry
