-- Prove2me | Theorems.hex_c5.hex_e9.Thm_BHPRindler_lemma_14
-- name    : BHPRindler.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:19.36341+00:00
-- url     : https://prove2.me/theorems/c5e9de56-b2f5-503f-a8dd-be1201f7745e
-- title:
--   Lemma 14 — the diagonal part of $\sigma_A^{(k)}$ is $\frac1d(kI+\sum c_{ij}H_{ij}^{(k)})$ with $k$-independent coefficients
-- statement:
--   Let $d\ge2$ and $\beta\in\mathbb C^d$ a unit vector (input $\sum_i\beta_ia_i^\dagger|\mathrm{vac}\rangle$). There are coefficients $c_{ij}$ ($i\ne j$), independent of $k$, such that for every $k\ge1$ the diagonal part of the output block $\sigma_A^{(k)}$ in the occupation basis equals $\frac1d\big(kI+\sum_{i\ne j}c_{ij}H_{ij}^{(k)}\big)$, $H_{ij}^{(k)}$ the $k$-th completely symmetric representation of $H_{ij}=e_{ii}-e_{jj}$. (One choice is $c_{ij}=|\beta_i|^2$.)
--
--   Differences from the source:
--   - encoding: blocks indexed by k ≥ 1 (σ_A^{(k)}, σ_C^{(k)}) → Lean index k′ = k − 1 ≥ 0: sigmaA d β k′ = σ_A^{(k′+1)} on Sym^{k′+1}, sigmaC d β k′ = σ_C^{(k′+1)} on Sym^{k′}; reason: avoids natural-number subtraction k − 1; same family of statements
--   - encoding: input qudit Σ βᵢ a_i†|vac⟩ (normalized, standing assumption of Sec. 3.2) → unit vector β : Fin d → ℂ (DepolGaussian.IsUnitVec); reason: same inputs
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Lemma 14, p. 22

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Lemma 14** (arXiv:1007.0997v3, p. 22). For `d ≥ 2` and a normalized input
`∑ᵢ βᵢ a_i†|vac⟩` there are coefficients `c_{ij}` (`i ≠ j`), independent of `k`, such that for
every `k ≥ 1` the diagonal part of the output block `σ_A^{(k)}` is
`(1/d)(k I + ∑_{i≠j} c_{ij} H_{ij}^{(k)})` (Lean index `k = k' + 1`, `sigmaA d β k' = σ_A^{(k'+1)}`). -/
theorem lemma_14 (d : ℕ) (hd : 2 ≤ d) (β : Fin d → ℂ) (hβ : DepolGaussian.IsUnitVec β) :
    ∃ c : {p : Fin d × Fin d // p.1 ≠ p.2} → ℂ, ∀ k : ℕ,
      diagPart (sigmaA d β k) =
        (1 / (d : ℂ)) • (((k : ℂ) + 1) • (1 : Matrix (Sym d (k + 1)) (Sym d (k + 1)) ℂ) +
          ∑ p, c p • dGamma d (k + 1) (genH p)) := by sorry

end BHPRindler
