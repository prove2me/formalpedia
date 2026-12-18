-- Prove2me | Theorems.hex_d3.hex_1a.Thm_KDistinctLB_theorem_5_2
-- name    : KDistinctLB.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:45.931147+00:00
-- url     : https://prove2.me/theorems/d31a437c-1a14-5ee3-bd41-f6c0adaa8e8c
-- title:
--   Theorem 5.2 — Element Distinctness: $\Upsilon^-\mathcal X_{\le t}$ is $O(1/n)$-anti-concentrated for $t\le n/2$
-- statement:
--   There is an absolute constant $C$ with the following property. Let $M$ be the collection of all partitions of $[n]$ with exactly one pair and $n-2$ singletons, uniformly distributed, in the relaxed setting, with responses the $2$-subsets $\rho$ of $[n]$, $M_\rho$ the partitions whose pair is $\rho$, and $L^+_\mu$ the supersets of the pair of $\mu$. Then for every $t\le n/2$, every $\rho$ and every $\phi\in\mathcal X_{\le t}$,
--   $$\|M_\rho\Upsilon^-\phi\|\le\frac Cn\,\|\Upsilon^-\phi\| .$$
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - generalization: 0 < γ < 1 (Definition 3.8) → any real γ ≥ 0; reason: the statement holds for every γ ≥ 0 by the same proof; this lets O(1/n)- and O(1/√n)-anti-concentration be stated for all n
--   - encoding: M = all partitions with exactly one pair and n − 2 singletons → the orbit of any such partition μ₀; M_ρ and L⁺ through Definition 4.7 with k = 2; reason: the orbit is exactly this set; for such μ, ρ ⊆ some block iff ρ is the pair, and |S ∩ B| ≥ 2 for some B iff S contains the pair
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 29, Theorem 5.2

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

namespace KDistinctLB

/-- **Theorem 5.2** (Element Distinctness, anti-concentration; arXiv:2604.05133v2, p. 29). There is
an absolute constant `C` such that: for the relaxed Element Distinctness problem (types: all
partitions of `[n]` with exactly one pair and `n − 2` singletons — the orbit of any such `μ₀` —
uniformly distributed; responses the 2-subsets; `L⁺_μ` the supersets of the pair) and every
`t ≤ n/2`, the subspace `Υ⁻X_{≤t}` is `C/n`-anti-concentrated: `‖M_ρΥ⁻ϕ‖ ≤ (C/n)‖Υ⁻ϕ‖` for all
`ρ` and `ϕ ∈ X_{≤t}`. -/
theorem theorem_5_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q],
      ∀ μ₀ : Setoid (Fin n), (∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) →
      ∀ t : ℕ, 2 * t ≤ n → ∀ (ρ : KSub n 2), ∀ φ ∈ Xle n q t,
        ‖app ((kEqOrbit (q := q) 2 μ₀).Mrho ρ)
            (app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ)‖ ≤
          C / n * ‖app ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀)))) φ‖ := by sorry

end KDistinctLB
