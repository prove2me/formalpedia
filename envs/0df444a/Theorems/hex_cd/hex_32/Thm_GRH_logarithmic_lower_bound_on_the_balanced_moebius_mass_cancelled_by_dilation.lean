-- Prove2me | Theorems.hex_cd.hex_32.Thm_GRH_logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation
-- name    : GRH.logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T17:46:16.845003+00:00
-- url     : https://prove2.me/theorems/cd32fde4-63fc-50e5-af0a-7e5c39c2e70d
-- title:
--   The two signs cancelled by prime dilation each exceed every fixed sublinear power
-- statement:
--   Fix q>0 and a prime p congruent to 1 modulo q. At N=u² the deleted signed sum is zero. Each of its positive and absolute negative weights is at least u² divided by [4pφ(q)(1+log(u+1))]² for every sufficiently large u, simultaneously in every reduced class. Consequently each weight eventually exceeds B(u²+1)^θ for every fixed θ<1 and real B.
-- source:
--   Formalized for the centered Möbius progression theorem and its balanced-factor estimate on Prove2Me. Unique factorization, the accepted prime-counting estimates and the exact prime-dilation pairing.

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius

theorem GRH.logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation :
    (∀ (q : ℕ) (a : ZMod q) (p u : ℕ), p.Prime → p≤u.sqrt →
      ((primeBlock (1:ZMod q) u.sqrt (u/p)).card:ℝ)*((primeBlock a u.sqrt (u/p)).card:ℝ) ≤
        mass a p u.sqrt (u^2)) ∧
    (∀ (q : ℕ) [NeZero q] (p : ℕ), p.Prime →
      ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
        (u:ℝ)^2 ≤ (4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1)))^2*
          mass (a:ZMod q) p u.sqrt (u^2)) ∧
    (∀ (q : ℕ) [NeZero q] (p : ℕ), p.Prime → (p:ZMod q)=1 →
      ∀ θ B : ℝ, θ<1 → ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
        B*((u:ℝ)^2+1)^θ < (∑ n ∈ removed p u.sqrt (u^2), max (term (a:ZMod q) u.sqrt n) 0) ∧
        B*((u:ℝ)^2+1)^θ < (∑ n ∈ removed p u.sqrt (u^2), max (-term (a:ZMod q) u.sqrt n) 0)) := by sorry
