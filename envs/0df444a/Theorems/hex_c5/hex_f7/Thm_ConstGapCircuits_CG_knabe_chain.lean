-- Prove2me | Theorems.hex_c5.hex_f7.Thm_ConstGapCircuits_CG_knabe_chain
-- name    : ConstGapCircuits.CG.knabe_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:21:44.677923+00:00
-- url     : https://prove2.me/theorems/c5f766be-7ea3-59d7-ab47-ac8950db8d16
-- title:
--   Knabe's bound for a chain of projectors
-- statement:
--   Let $F_0,\dots,F_{m-1}$ be orthogonal projectors such that $F_iF_j=F_jF_i$ whenever $|i-j|\ge2$, and let $\Delta\le1$ satisfy, for every adjacent pair,
--
--   $$(F_i+F_{i+1})^2\succeq\Delta\,(F_i+F_{i+1}).$$
--
--   Then $H=\sum_iF_i$ satisfies
--
--   $$H^2\succeq(2\Delta-1)\,H.$$
--
--   This is (1.9)--(1.11) and (2.11)--(2.13) of the source (Knabe's method).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), eqs. (1.9)--(1.11), (2.11)--(2.13)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.knabe_chain {d m : ℕ} (F : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hF : ∀ i, F i * F i = F i ∧ (F i).IsHermitian)
    (hcomm : ∀ i j : Fin m, i.val + 2 ≤ j.val → F i * F j = F j * F i)
    (Δ : ℝ) (hΔ : Δ ≤ 1)
    (hloc : ∀ i j : Fin m, j.val = i.val + 1 → ((F i + F j) ^ 2 - (Δ : ℂ) • (F i + F j)).PosSemidef) :
    ((∑ i, F i) ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) • ∑ i, F i).PosSemidef := by sorry

end ConstGapCircuits
