-- Prove2me | Theorems.hex_6d.hex_2c.Thm_Helfgott_phi_integrals_book
-- name    : Helfgott.phi_integrals_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:09:30.503338+00:00
-- url     : https://prove2.me/theorems/6d2c66e4-e809-5aad-b74c-b2e3ac565b29
-- title:
--   Explicit integrals of the Mellin weight phi
-- statement:
--   Explicit integral bounds for the Mellin weight phi(w) = w^2 exp(-w^2/2).
--
--   For 0 < w0 <= 1:
--   (1) the truncated weighted integral of max(1,1/w)*phi(w) over [w0,infinity) is at most 1.398;
--   (2) the mass of phi on (0,w0) is at most w0^3/3.
--
--   These are the two numerical inputs consumed by the level-wise minor-arc bound for the eta_* exponential sum. The first bound uses exp(-u) >= Taylor polynomial of degree 6 on [0,1] to show integral_0^1 exp(-w^2/2) >= 0.8556, together with the Gaussian tail integral; the second uses exp(-w^2/2) <= 1 pointwise on (0,w0).
-- source:
--   calr3/ternary-goldbach TernaryGoldbach/MinorArcs/PhiIntegrals.lean

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem phi_integrals_book {w₀ : ℝ} (hw₀ : 0 < w₀) (hw₀1 : w₀ ≤ 1) :
    (∫ w in Set.Ici w₀, max 1 (1 / w) * phi w) ≤ 1.398 ∧
    (∫ w in Set.Ioo 0 w₀, phi w) ≤ w₀ ^ 3 / 3 := by sorry

end Helfgott
