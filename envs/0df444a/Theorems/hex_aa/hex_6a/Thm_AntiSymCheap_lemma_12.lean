-- Prove2me | Theorems.hex_aa.hex_6a.Thm_AntiSymCheap_lemma_12
-- name    : AntiSymCheap.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:05.167076+00:00
-- url     : https://prove2.me/theorems/aa6a3ffc-814c-5f5c-942f-b0d4b39fc3a6
-- title:
--   Lemma 12: $\langle\psi|B_S|\psi\rangle=0$ if $|S|=\lambda'_1$ and $\ge(\lambda'_1-k)/((n-k)(k+1))$ otherwise
-- statement:
--   Let $\lambda\vdash_d n$, and let $\psi$ be a unit vector in the $\lambda$-isotypic component. Let $S\subseteq[n]$ with $|S|=k<n$ and $\Pi^S_{\rm anti}\psi=\psi$, and let $B_S=\frac1{n-k}\sum_{j\notin S}A_{S,j}$. Then:
--   - if $k=\lambda'_1$, $\langle\psi|B_S|\psi\rangle=0$;
--   - otherwise $\langle\psi|B_S|\psi\rangle$ is real and $\ge\frac{\lambda'_1-k}{(n-k)(k+1)}$.
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - encoding: |S| = k (any k) → k = |S| < n; reason: B_S = (1/(n − k)) Σ_{j∉S} A_{S,j} is undefined for k = n (empty sum, division by 0); only that case is excluded
--   - encoding: "⟨ψ|B_S|ψ⟩ ≥ (λ′_1 − k)/((n − k)(k + 1)) otherwise" → for k ≠ λ′_1: Im⟨ψ|B_S|ψ⟩ = 0 and Re⟨ψ|B_S|ψ⟩ ≥ (λ′_1 − k)/((n − k)(k + 1)); reason: an inequality for a complex number asserts that it is real
-- source:
--   arXiv:2610.06737v1, Lemma 12, p. 18

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 12

arXiv:2610.06737v1, Lemma 12, p. 18.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 12 (p. 18, Eqs. (48)-(51)): let `|ψ⟩` be an `n`-qudit state in the `λ`-isotypic
component, `S ⊆ [n]` with `|S| = k < n` and `Π^S_anti|ψ⟩ = |ψ⟩`, and
`B_S = (1/(n−k)) Σ_{j ∉ S} A_{S,j}`. Then `⟨ψ|B_S|ψ⟩ = 0` if `k = λ'_1`, and otherwise
`⟨ψ|B_S|ψ⟩` is real and `≥ (λ'_1 − k)/((n − k)(k + 1))`. -/
theorem lemma_12 (d n : ℕ) (μ : Partition d n) (S : Finset (Fin n)) (hS : S.card < n)
    (ψ : Vec d n) (hψ : star ψ ⬝ᵥ ψ = 1) (hiso : isotypicProjector μ *ᵥ ψ = ψ)
    (hanti : antiProjOn d S *ᵥ ψ = ψ) :
    (S.card = firstColLen μ.val → star ψ ⬝ᵥ (avgGrowthOp d S *ᵥ ψ) = 0) ∧
      (S.card ≠ firstColLen μ.val →
        (star ψ ⬝ᵥ (avgGrowthOp d S *ᵥ ψ)).im = 0 ∧
          ((firstColLen μ.val : ℝ) - S.card) / (((n : ℝ) - S.card) * ((S.card : ℝ) + 1)) ≤
            (star ψ ⬝ᵥ (avgGrowthOp d S *ᵥ ψ)).re) := by sorry

end AntiSymCheap
