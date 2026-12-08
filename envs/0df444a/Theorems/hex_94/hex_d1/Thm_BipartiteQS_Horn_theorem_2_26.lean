-- Prove2me | Theorems.hex_94.hex_d1.Thm_BipartiteQS_Horn_theorem_2_26
-- name    : BipartiteQS.Horn.theorem_2_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:25.492658+00:00
-- url     : https://prove2.me/theorems/94d17142-66e6-57d6-8632-85f95a95ea1e
-- title:
--   Theorem 2.26 — if $c^\lambda_{\mu\nu}\ne0$, states $A$, $B$ have spectra $\bar\mu$, $\bar\nu$ and $pA+(1-p)B$ has spectrum $\bar\lambda$, $p=|\mu|/|\lambda|$
-- statement:
--   Let $\mu\vdash(k_1,d)$, $\nu\vdash(k_2,d)$ and $\lambda\vdash(k_1+k_2,d)$ be Young frames with at most $d$ rows, with $\lambda\ne\emptyset$, and suppose the Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ (the multiplicity of $V_\mu\otimes V_\nu$ in the restriction of the Specht module $V_\lambda$ to $S_{k_1}\times S_{k_2}$) is nonzero. Put $p=|\mu|/|\lambda|=k_1/(k_1+k_2)$. Then there exist quantum states (density operators) $A$ and $B$ on $\mathbb C^d$ such that, with $C=pA+(1-p)B$,
--   $$\operatorname{Spec}A=\bar\mu,\qquad\operatorname{Spec}B=\bar\nu,\qquad\operatorname{Spec}C=\bar\lambda,$$
--   where $\bar\mu=\mu/|\mu|$ etc. (padded with zeros to vectors of $\mathbb R^d$) and spectra are in nonincreasing order. The equation for $\operatorname{Spec}A$ is required only when $\mu\ne\emptyset$, and the one for $\operatorname{Spec}B$ only when $\nu\ne\emptyset$, since $\bar\mu$ is undefined for $\mu=\emptyset$.
--
--   Differences from the source:
--   - reading: Spec A = µ̄ and Spec B = ν̄ with µ̄ = µ/|µ|, ν̄ = ν/|ν| → Spec A = µ̄ required when |µ| > 0 and Spec B = ν̄ when |ν| > 0; for µ = ∅ (p = 0), resp. ν = ∅ (p = 1), A (resp. B) is only required to be a state; reason: µ̄ = µ/0 is undefined for µ = ∅; reading it as the zero vector would make the claim false (no state has spectrum 0) although c^ν_{∅ν} = 1; when µ = ∅, p = 0 and A does not enter C, so any state realises the remaining two equations
--   - encoding: c^λ_{µν} ≠ 0 with p = |µ|/|λ| and λ̄ = λ/|λ| → hypothesis 0 < k₁ + k₂ = |λ|; reason: for λ = ∅ the weight p = |µ|/|λ| and λ̄ are undefined (0/0); the condition excludes only this undefined case
--   - encoding: frames µ, ν, λ with c^λ_{µν} ≠ 0, density operators on ℂ^d with d the number of rows of λ (proof, p. 65) → frames µ ⊢ (k₁, d), ν ⊢ (k₂, d), λ ⊢ (k₁+k₂, d) for any d at least the number of rows (published Partition), spectra zero-padded in ℝ^d; reason: c^λ_{µν} ≠ 0 forces µ, ν ⊆ λ, so all three frames have at most as many rows as λ; padding spectra by zeros is the same instance on a larger space
--   - encoding: c^λ_{µν}, the multiplicity of V_µ ⊗ V_ν in V_λ↓_{S_{k₁}×S_{k₂}} (2.11) → lrCoeff µ ν λ = dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν); reason: Schur's lemma (Theorem 2.6) identifies the multiplicity with this dimension; same value
--   - encoding: quantum states A, B with Spec A = µ̄, Spec B = ν̄, Spec C = λ̄, C = pA + (1−p)B → IsDensityMatrix A, IsDensityMatrix B, IsSpectrumOf A µ̄, IsSpectrumOf B ν̄, IsSpectrumOf (pA + (1−p)B) λ̄ with p = k₁/(k₁+k₂) written out; reason: IsSpectrumOf ρ r says that ρ is a density operator with nonincreasingly ordered spectrum r; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.26, p. 65

import Mathlib
import Definitions.hex_e1.hex_74.Def_BipartiteQS_Horn_Basic

set_option autoImplicit false

namespace BipartiteQS.Horn

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.26, p. 65: if `c^λ_{µν} ≠ 0` for Young frames `µ ⊢ (k₁, d)`, `ν ⊢ (k₂, d)`,
`λ ⊢ (k₁ + k₂, d)` with `λ ≠ ∅`, there are density operators (quantum states) `A`, `B` on `ℂ^d`
with `Spec A = µ̄` (when `µ ≠ ∅`), `Spec B = ν̄` (when `ν ≠ ∅`) and `Spec C = λ̄`, where
`p = |µ|/|λ| = k₁/(k₁ + k₂)` and `C = pA + (1 − p)B` (`λ̄ = λ/|λ|`, zero-padded, spectra
nonincreasing). For `µ = ∅` (`p = 0`) the normalisation `µ̄ = µ/0` is undefined and `A` is only
required to be a state (likewise `B` for `ν = ∅`, `p = 1`). -/
theorem theorem_2_26 {d k₁ k₂ : ℕ} (mu : Partition d k₁) (nu : Partition d k₂)
    (la : Partition d (k₁ + k₂)) (hla : 0 < k₁ + k₂) (hc : lrCoeff mu nu la ≠ 0) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix A ∧ IsDensityMatrix B ∧
      (0 < k₁ → IsSpectrumOf A (youngFrac mu)) ∧
      (0 < k₂ → IsSpectrumOf B (youngFrac nu)) ∧
      IsSpectrumOf
        ((((k₁ : ℝ) / ((k₁ + k₂ : ℕ) : ℝ) : ℝ) : ℂ) • A +
          (((1 - (k₁ : ℝ) / ((k₁ + k₂ : ℕ) : ℝ)) : ℝ) : ℂ) • B)
        (youngFrac la) := by sorry

end BipartiteQS.Horn
