-- Prove2me | Theorems.hex_66.hex_f1.Thm_IncentInfoAcq_cutoff_expected_concave
-- name    : IncentInfoAcq.cutoff_expected_concave
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:40.16814+00:00
-- url     : https://prove2.me/theorems/66f171d9-cedc-5928-afba-6c7e9c5cf400
-- title:
--   Concavity of $E(\cdot;d)$ (Section 6) — $\lambda\mapsto E(\lambda;d)$ is concave on $[0,\infty)$, hence so is $E(\cdot;d)-c$ for $c\in\mathcal C$
-- statement:
--   For any cutoff $d \ge 0$, the function $\lambda \mapsto E(\lambda; d)$ is concave on $[0,\infty)$. Consequently $E(\cdot; d) - c(\cdot)$ is concave on $[0,\infty)$ for every cost $c$ satisfying Assumption 1.
--
--   Differences from the source:
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
--   - encoding: C = {c ∈ C¹([0, ∞)) : c(0) = 0, c nondecreasing and convex} (Assumption 1) → CostClassC c: ContDiffOn ℝ 1 c [0, ∞), c 0 = 0, MonotoneOn and ConvexOn on [0, ∞); reason: c : ℝ → ℝ used on [0, ∞) only; C¹ on the closed half-line is one-sided at 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Section 6, p. 28; computation p. 60

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation

namespace IncentInfoAcq

/-- **Concavity of `E(·; d)`** (arXiv:2410.13978v5, Section 6, p. 28; computation p. 60). For any
cutoff `d`, the function `λ ↦ E(λ; d)` is concave on `[0, ∞)`. Consequently `E(·; d) − c(·)` is
concave under Assumption 1. -/
theorem cutoff_expected_concave (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (d : ℝ) (hd : 0 ≤ d) :
    ConcaveOn ℝ (Set.Ici 0) (fun lam => E ϕ lam (cutoff d)) ∧
      ∀ c : ℝ → ℝ, CostClassC c → ConcaveOn ℝ (Set.Ici 0) (fun lam => E ϕ lam (cutoff d) - c lam) := by sorry

end IncentInfoAcq
