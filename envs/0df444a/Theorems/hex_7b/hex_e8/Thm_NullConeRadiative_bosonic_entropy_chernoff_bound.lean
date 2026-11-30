-- Prove2me | Theorems.hex_7b.hex_e8.Thm_NullConeRadiative_bosonic_entropy_chernoff_bound
-- name    : NullConeRadiative.bosonic_entropy_chernoff_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:33:21.474381+00:00
-- url     : https://prove2.me/theorems/7be85e4b-eff1-5cac-a0ce-63688558a2fc
-- title:
--   Thermal partition bound on the number of admissible radiative states
-- statement:
--   For a nonempty finite family of bosonic occupation states at energy at most E and any beta>0, log of its cardinality is at most beta E minus the sum of log(1-exp(-beta omega)) over all modes used by the family. If the corresponding positive thermal series converges, the bound also holds with the sum over the full spectrum. The bound holds for every beta, so it can be optimized in beta.
-- source:
--   Edwin Rosero, Theorem 6.2, Chernoff / Berezin–Lieb bound. This finite-family argument applies to the whole spherical sublevel once its finiteness is established. It works for infinitely many available modes. Identifying the sharp coefficient of the large-area asymptotic requires the source spectrum's heat-trace asymptotic. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset

theorem NullConeRadiative.bosonic_entropy_chernoff_bound {ι : Type*} [DecidableEq ι] (S : Finset (ι →₀ ℕ)) (hS : S.Nonempty)
    (ω : ι → ℝ) (hw : ∀ i, 0 < ω i) (β E : ℝ) (hβ : 0 < β)
    (budget : ∀ n ∈ S, n.sum (fun i k => (k : ℝ)*ω i) ≤ E) :
    let M := S.biUnion (fun n => n.support)
    Real.log (S.card : ℝ) ≤ β*E - ∑ i ∈ M, Real.log (1-Real.exp (-β*ω i)) ∧
    (Summable (fun i => -Real.log (1-Real.exp (-β*ω i))) →
      Real.log (S.card : ℝ) ≤ β*E + ∑' i, -Real.log (1-Real.exp (-β*ω i))) := by sorry
