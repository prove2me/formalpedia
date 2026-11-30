-- Prove2me | Theorems.hex_c1.hex_51.Thm_FacilityIncompatibilities_UniformMatroid_LS_approx_analysis
-- name    : FacilityIncompatibilities.UniformMatroid.LS.approx_analysis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:18.737647+00:00
-- url     : https://prove2.me/theorems/c151b2cd-68ab-4932-8e14-edfcedb23f1e
-- title:
--   Approximation guarantee of an approximately locally optimal solution
-- statement:
--   Let $I$ be a valid FL-MI instance with uniform opening cost $f$, $\kappa>0$, $\delta\ge0$, and let $S$ be feasible with an optimal assignment $\sigma$. Write $\Phi(X)=A(X)+\kappa f|X|$. Assume dual certificates
--   $$A(X)\le\sum_jp_j-\sum_{i\in X}\max_{I\in\mathcal I}\sum_{j\in I}(p_j-d(j,i))$$
--   exist for $X=S$ and for every feasible toggle $X=S\triangle\{i\}$, and that every feasible toggle satisfies $(1-\delta)\Phi(S)\le\Phi(X)$. Then
--   $$\Big(1-\delta\,|V_F|\,\big(1+\tfrac1\kappa\big)\max(1,\kappa)\Big)\,\mathrm{cost}(S,\sigma)\ \le\ \max\!\Big(1+\tfrac2\kappa,\,1+\kappa\Big)\,\mathrm{OPT}.$$
--   With $\kappa=\sqrt2$ the factor is $1+\sqrt2$: this is the analysis of Theorem 3 (Lemmas 5, 6, 9, 10, 14, 15) for approximate local optima.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; Lemmas 5, 6, 9, 10, 14, 15 and the proof of Theorem 3 (§3)

import Mathlib
import Definitions.hex_30.hex_6c.Def_FacilityIncompatibilities_UniformMatroid_Model
set_option autoImplicit false

open scoped ENNReal
open FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem approx_analysis {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F]
    (I : Instance C F) (hI : I.Valid) (hU : I.IsUniform) (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (S : Finset F) (σ : C → F) (hσ : I.IsOptAssignment S σ)
    (hdualS : ∃ p : C → ℝ,
      I.connCost σ ≤ ∑ j, p j - ∑ i ∈ S, matroidMaxWeight I.M (fun j => p j - I.dist j i))
    (hloc : ∀ i : F, I.IsFeasible (symmDiff S {i}) →
      (∃ p : C → ℝ, (I.A (symmDiff S {i})).toReal ≤
        ∑ j, p j - ∑ i' ∈ symmDiff S {i}, matroidMaxWeight I.M (fun j => p j - I.dist j i')) ∧
      (1 - δ) * (I.connCost σ + κ * I.openCost S) ≤
        (I.A (symmDiff S {i})).toReal + κ * I.openCost (symmDiff S {i})) :
    (1 - δ * (Fintype.card F) * (1 + 1 / κ) * max 1 κ) * I.solCost S σ ≤
      max (1 + 2 / κ) (1 + κ) * I.OPT.toReal := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
