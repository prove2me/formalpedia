-- Prove2me | Theorems.hex_64.hex_9f.Thm_BassanSimonSkermanSpiro2026_light_degree_sq_sum_le
-- name    : BassanSimonSkermanSpiro2026.light_degree_sq_sum_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:17.515712+00:00
-- url     : https://prove2.me/theorems/649f7168-ece1-5fcc-bebb-5ec9650d2a1c
-- title:
--   Lemma 3.1 (iii): sum of squared light degrees <= 2 eta m^2
-- statement:
--   For eta > 0, the sum over the light vertices (degree at most eta e(G)) of the squared degree is at most 2 eta e(G)^2.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Lemma 3.1 (iii)

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem light_degree_sq_sum_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) (hη : 0 < η) :
    ∑ v ∈ lightSet G η, ((G.degree v : ℝ)) ^ 2 ≤ 2 * η * (numEdges G : ℝ) ^ 2 := by sorry

end BassanSimonSkermanSpiro2026
