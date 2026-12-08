-- Prove2me | Theorems.hex_82.hex_07.Thm_BipartiteQS_Horn_theorem_2_25
-- name    : BipartiteQS.Horn.theorem_2_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:25.053398+00:00
-- url     : https://prove2.me/theorems/8207f324-21f9-5812-994b-967b128f8532
-- title:
--   Theorem 2.25 — the spectra of $A$, $B$ and $pA+(1-p)B$ are limits of normalised triples $(\bar\mu_j,\bar\nu_j,\bar\lambda_j)$ with $c^{\lambda_j}_{\mu_j\nu_j}\ne0$
-- statement:
--   Let $A$ and $B$ be density operators on $\mathbb C^d$, let $p\in[0,1]$ and $C=pA+(1-p)B$, and let $\operatorname{Spec}A,\operatorname{Spec}B,\operatorname{Spec}C\in\mathbb R^d$ be their spectra in nonincreasing order. Then there is a sequence $(\mu_j,\nu_j,\lambda_j)_{j\in\mathbb N}$ of Young frames with at most $d$ rows, $|\lambda_j|=|\mu_j|+|\nu_j|$, such that the Littlewood–Richardson coefficient satisfies
--   $$c^{\lambda_j}_{\mu_j\nu_j}\ne0\quad\text{for all }j,$$
--   and, with $\bar\mu=\mu/|\mu|$ (padded with zeros to a vector of $\mathbb R^d$),
--   $$\lim_{j\to\infty}\bar\mu_j=\operatorname{Spec}A,\qquad\lim_{j\to\infty}\bar\nu_j=\operatorname{Spec}B,\qquad\lim_{j\to\infty}\bar\lambda_j=\operatorname{Spec}C.$$
--   Here $c^\lambda_{\mu\nu}$ is the multiplicity of $V_\mu\otimes V_\nu$ in the restriction of the Specht module $V_\lambda$ of $S_{|\lambda|}$ to $S_{|\mu|}\times S_{|\nu|}$, equivalently the multiplicity of $U_\lambda$ in $U_\mu\otimes U_\nu$ for $U(d)$.
--
--   Differences from the source:
--   - encoding: a sequence µ_j, ν_j, λ_j (of Young frames) with c^{λ_j}_{µ_jν_j} ≠ 0, the Littlewood–Richardson coefficient of U(d) → frames µ_j ⊢ (k₁(j), d), ν_j ⊢ (k₂(j), d), λ_j ⊢ (k₁(j) + k₂(j), d) (published Partition), normalised vectors youngFrac zero-padded in ℝ^d; reason: c^λ_{µν} for U(d) ((2.10)–(2.11)) is indexed by frames with at most d rows and |λ| = |µ| + |ν|, and the limits are vectors of ℝ^d; same instances
--   - encoding: c^λ_{µν}, the multiplicity of V_µ ⊗ V_ν in V_λ↓_{S_{k₁}×S_{k₂}} (2.11) → lrCoeff µ ν λ = dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν); reason: Schur's lemma (Theorem 2.6) identifies the multiplicity with this dimension; same value
--   - encoding: density operators A, B and C = pA + (1−p)B on ℂ^d with spectra µ, ν and λ → hypotheses IsSpectrumOf A r_A, IsSpectrumOf B r_B, IsSpectrumOf (pA + (1−p)B) r_C, with r_A, r_B, r_C in the conclusion; reason: every density operator has exactly one nonincreasingly ordered spectrum and IsSpectrumOf A r_A already says that A is a density operator; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.25, p. 62

import Mathlib
import Definitions.hex_e1.hex_74.Def_BipartiteQS_Horn_Basic

set_option autoImplicit false

namespace BipartiteQS.Horn

open Filter Topology
open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.25, p. 62: for all density operators `A`, `B` on `ℂ^d` and `p ∈ [0, 1]`, with
`C = pA + (1 − p)B` and spectra `r_A = Spec A`, `r_B = Spec B`, `r_C = Spec C` (nonincreasing
probability vectors, `IsSpectrumOf`), there is a sequence of Young frames `µ_j ⊢ (k₁(j), d)`,
`ν_j ⊢ (k₂(j), d)`, `λ_j ⊢ (k₁(j) + k₂(j), d)` such that `c^{λ_j}_{µ_j ν_j} ≠ 0` for all `j` and
`µ̄_j → Spec A`, `ν̄_j → Spec B`, `λ̄_j → Spec C` as `j → ∞` (`λ̄ = λ / |λ|`, zero-padded). -/
theorem theorem_2_25 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (rA rB rC : Fin d → ℝ) (hA : IsSpectrumOf A rA) (hB : IsSpectrumOf B rB)
    (hC : IsSpectrumOf ((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B) rC) :
    ∃ (k₁ k₂ : ℕ → ℕ) (mu : ∀ j, Partition d (k₁ j)) (nu : ∀ j, Partition d (k₂ j))
      (la : ∀ j, Partition d (k₁ j + k₂ j)),
      (∀ j, lrCoeff (mu j) (nu j) (la j) ≠ 0) ∧
      Tendsto (fun j => youngFrac (mu j)) atTop (𝓝 rA) ∧
      Tendsto (fun j => youngFrac (nu j)) atTop (𝓝 rB) ∧
      Tendsto (fun j => youngFrac (la j)) atTop (𝓝 rC) := by sorry

end BipartiteQS.Horn
