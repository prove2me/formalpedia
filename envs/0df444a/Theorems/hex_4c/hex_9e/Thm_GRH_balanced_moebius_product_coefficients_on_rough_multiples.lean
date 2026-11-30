-- Prove2me | Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
-- name    : GRH.balanced_moebius_product_coefficients_on_rough_multiples
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T17:46:53.546124+00:00
-- url     : https://prove2.me/theorems/4c9e7ca9-e5ba-49f1-a5f9-cd528cd6d115
-- title:
--   Balanced Möbius products on a small core and a rough factor
-- statement:
--   For 1≤V and V²≤N, sum the grouped coefficients in any residue class to obtain the original long sum. For a coprime product br>V with rad(b)≤V and all prime factors of r above V, the coefficient is exactly μ(b)(1+μ(r)). A qualifying base n therefore has the opposite coefficient at pn.
-- source:
--   Formalized for the centered Möbius progression theorem and its balanced-factor estimate on Prove2Me. Builds on the accepted two-cutoff Möbius identity, https://prove2.me/submissions/c485696d-97c2-4baf-a6a1-3a401c4c7b11 .

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius

theorem GRH.balanced_moebius_product_coefficients_on_rough_multiples :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N V : ℕ), 1≤V → V*V≤N →
      longSum a N V V = ∑ n ∈ Ioc 0 N, term a V n) ∧
    (∀ V b r : ℕ, b≠0 → rough V r → b.Coprime r → rad b≤V → V<b*r →
      coef V (b*r)=mu b*(1+mu r)) ∧
    (∀ p V n : ℕ, p.Prime → pairable p V n → V<n → coef V (p*n) = -coef V n) := by sorry
