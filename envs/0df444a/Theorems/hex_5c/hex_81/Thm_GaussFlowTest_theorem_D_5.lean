-- Prove2me | Theorems.hex_5c.hex_81.Thm_GaussFlowTest_theorem_D_5
-- name    : GaussFlowTest.theorem_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:55.032964+00:00
-- url     : https://prove2.me/theorems/5c81226f-77d2-5529-921f-2d3c91727bce
-- title:
--   Theorem D.5 — a spectral gap of the overlapping average $T$ gives $\|\chi_\psi\|^2\ge R(\kappa-R)$ and $\|\nabla R\|^2\ge4q^2R(\kappa-R)$
-- statement:
--   Let $q\ge1$, $m\ge2$, and let $B_1,\dots,B_m$ be blocks of $q$ copies covering $N$ copies, any two distinct blocks sharing exactly one copy. Let $P$ be a permutation-invariant orthogonal projector on $H^{\otimes q}$, $P_{B_i}$ its placement on $B_i$ and $T=\frac1m\sum_iP_{B_i}$ (D.39). If $\operatorname{spec}(T)\subseteq\{1\}\cup[0,\beta]$ with $0\le\beta<(m-1)/m$ (D.40) and $\kappa=1-\frac{m}{m-1}\beta$ (D.41), then every unit $\psi$ satisfies $\|\chi_\psi\|^2\ge R(\psi)(\kappa-R(\psi))$ (D.42) and $\|\nabla R(\psi)\|^2\ge4q^2R(\psi)(\kappa-R(\psi))$ (D.44).
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: blocks $B_i$ and $P_{B_i}=P\otimes I$ → embeddings $e_i:\mathrm{Fin}\,q\hookrightarrow\mathrm{Fin}\,N$ and `placeK` (range: all slices in $\operatorname{ran}P$); reason: same operators
--   - encoding: $\nabla R(\psi)$ → every $w$ with `IsSphereGrad (rejProb K) ψ w`; reason: the sphere gradient is unique and exists by Lemma D.1
-- source:
--   arXiv:2609.40270v1, Theorem D.5, p. 29

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Theorem D.5** (overlapping projections), arXiv:2609.40270v1, p. 29.
Let `m ≥ 2` blocks `B_i` of `q` copies, any two sharing exactly one copy, cover `N` copies; `P` a
permutation-invariant projector on `H^{⊗q}` and `T = (1/m) ∑ P_{B_i}` (D.39). If
`spec(T) ⊆ {1} ∪ [0, β]`, `0 ≤ β < (m − 1)/m` (D.40), and `κ = 1 − mβ/(m − 1)` (D.41), then every unit
`ψ` has `‖χ_ψ‖² ≥ R(ψ)(κ − R(ψ))` (D.42) and `‖∇R(ψ)‖² ≥ 4q² R(ψ)(κ − R(ψ))` (D.44). -/
theorem theorem_D_5 {ι : Type*} (q N m : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m)
    (e : Fin m → (Fin q ↪ Fin N)) (he : IsOverlappingBlocks e)
    (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (hK : PermInvariant K)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β < ((m : ℝ) - 1) / m) (hspec : SpecGap (overlapAvg e K) β)
    (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    ∀ χ : Ell2 ι, IsChi K ψ χ →
      rejProb K ψ * ((1 - (m : ℝ) / ((m : ℝ) - 1) * β) - rejProb K ψ) ≤ ‖χ‖ ^ 2 ∧
        ∀ w : Ell2 ι, IsSphereGrad (rejProb K) ψ w →
          4 * (q : ℝ) ^ 2 * (rejProb K ψ * ((1 - (m : ℝ) / ((m : ℝ) - 1) * β) - rejProb K ψ)) ≤
            ‖w‖ ^ 2 := by sorry

end GaussFlowTest
