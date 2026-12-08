-- Prove2me | Theorems.hex_bd.hex_60.Thm_IndistCorr_lemma_4_1_bosons
-- name    : IndistCorr.lemma_4_1_bosons
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:41.591808+00:00
-- url     : https://prove2.me/theorems/bd6039a2-a804-54c7-921f-bf1d58d69ee6
-- title:
--   Lemma 4.1 (bosons) (corrected: independent $\alpha,\beta$): two bosons in $\mathbb C^3$ have Slater rank one iff $\sum v_{ij}v_{kl}\varepsilon_{ik\alpha}\varepsilon_{jl\beta}=0$ for all $\alpha,\beta$
-- statement:
--   Let $|v\rangle=\sum_{i,j=1}^3v_{ij}b^\dagger_ib^\dagger_j|0\rangle$ be a two-boson state in a three-dimensional single-particle space. Then $|v\rangle$ has Slater rank one if and only if for all $1\le\alpha,\beta\le3$,
--   $$\sum_{i,j,k,l=1}^3v_{ij}v_{kl}\,\varepsilon_{ik\alpha}\varepsilon_{jl\beta}=0.$$
--   (The printed (67) takes $\beta=\alpha$; that version is false.)
--
--   Differences from the source:
--   - correction: (67): Σ vᵢⱼ vₖₗ ε_{ikα} ε_{jlα} = 0 for all α (the same α in both ε) → Σ vᵢⱼ vₖₗ ε_{ikα} ε_{jlβ} = 0 for all α, β; reason: with one α the sum is 2(v_ββ v_γγ − v_βγ²), a principal 2×2 minor, and v = (1/√18)[[1,1,1],[1,1,−1],[1,−1,1]] has all principal 2×2 minors 0 but det v = −4·18^{−3/2} ≠ 0 (Slater rank 3); independent α, β give all 2×2 minors, whose vanishing is rank ≤ 1 (the printed form is stated in lemma_4_1_bosons_printed_false; DISPROOF.md)
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: bosonic Slater rank = number of nonzero entries of (9) → rank(v); reason: (9) has rank r and v ↦ UvUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.1 (bosons), p. 24 (PDF 24)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.1 (bosons)** (arXiv:quant-ph/0203060v1, p. 24; corrected: independent `α, β`). A two-boson
state `|v⟩ = Σᵢⱼ vᵢⱼ b†ᵢ b†ⱼ|0⟩` in a three-dimensional single-particle space has Slater rank one
if and only if `Σ_{ijkl} vᵢⱼ vₖₗ ε_{ikα} ε_{jlβ} = 0` for all `α, β` (printed (67): `β = α`,
which is false; see `lemma_4_1_bosons_printed_false`). -/
theorem lemma_4_1_bosons (v : Matrix (Fin 3) (Fin 3) ℂ) (hv : IsBosState2 v) :
    bosSlaterRank v = 1 ↔ ∀ α β : Fin 3,
      ∑ i, ∑ j, ∑ k, ∑ l, v i j * v k l * (levi ![i, k, α] : ℂ) * (levi ![j, l, β] : ℂ) = 0 := by sorry

end IndistCorr
