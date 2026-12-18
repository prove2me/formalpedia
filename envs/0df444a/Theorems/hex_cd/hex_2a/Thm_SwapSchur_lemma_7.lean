-- Prove2me | Theorems.hex_cd.hex_2a.Thm_SwapSchur_lemma_7
-- name    : SwapSchur.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:50.274075+00:00
-- url     : https://prove2.me/theorems/cd2ab9ec-9d47-5907-be8b-b9dc5e8fa429
-- title:
--   Lemma 7: in the (2,1^{k−1}) sector the SWAP test accepts with probability 1/k
-- statement:
--   On $k+1$ qudits (registers $0,\dots,k$; $k\ge1$) let $|\Lambda\rangle=|0\wedge\cdots\wedge(k-1)\rangle$ on registers $1,\dots,k$ and $\sigma=\mathcal T(|0\rangle\langle0|\otimes|\Lambda\rangle\langle\Lambda|)$. Then
--
--   1. $\mathrm{Tr}[\tfrac{I+P_{(0,1)}}2\sigma]=1/k$;
--   2. the same holds for every permutation-invariant state supported on the $(2,1^{k-1})$ isotypic sector;
--   3. for every state supported on the $(2,1^{k-1})$ sector, a SWAP test on a uniformly random pair of qudits returns the symmetric outcome with probability $1/k$: $\binom{k+1}2^{-1}\sum_{i<j}\mathrm{Tr}[\tfrac{I+P_{(i,j)}}2\rho]=1/k$.
--
--   Differences from the source:
--   - reading: "any permutation invariant state, ω ⊗ I_{P(2,1^{k−1})}, supported on the (2, 1^{k−1}) isotypic sector" → every density matrix σ with Π_λσΠ_λ = σ and P_πσP_π† = σ for all π; reason: the normalization 1/dim P is implicit in "state"; permutation-invariant states of the sector are exactly ω ⊗ I/dim P
--   - reading: "a uniformly random pair of qudits" → the uniform average over the C(k + 1, 2) unordered pairs i < j; reason: a SWAP test is symmetric in its two qudits
--   - encoding: λ = (2, 1^{k−1}) on k + 1 qudits, d ≥ k → a partition lam ⊢ k + 1 with at most d rows whose row lengths are 2 :: replicate (k − 1) 1, and k ≥ 1; reason: Lean convention; such a partition exists exactly when d ≥ k and is unique, so d ≥ k needs no separate hypothesis
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 7, p. 43

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 7**, arXiv:2610.02103v1, pp. 43-44. On `k + 1` qudits (registers `0, …, k`; `k ≥ 1`;
`d ≥ k` follows from `λ` having `k` rows and at most `d`) let `|Λ⟩ = |0 ∧ 1 ∧ ⋯ ∧ (k − 1)⟩` on registers `1, …, k` and `σ = T(|0⟩⟨0| ⊗ |Λ⟩⟨Λ|)`.
(i) The SWAP test on registers `0, 1` accepts with probability `Tr[((I + P_{(0,1)})/2) σ] = 1/k`.
(ii) The same holds for every permutation-invariant state supported on the `(2, 1^{k−1})`
isotypic sector.
(iii) A SWAP test on a uniformly random pair of qudits of an arbitrary state supported on the
`(2, 1^{k−1})` sector returns the symmetric outcome with probability `1/k`. -/
theorem lemma_7 {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let v0 : Vec (k + 1) d := fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0
    let r0 : Fin (k + 1) := 0
    let r1 : Fin (k + 1) := ⟨1, by omega⟩
    (symPair d r0 r1 * twirl (proj v0)).trace.re = 1 / (k : ℝ) ∧
    (∀ σ : Op (k + 1) d, IsDensity σ → isotypicProjector lam * σ * isotypicProjector lam = σ →
      (∀ π : Equiv.Perm (Fin (k + 1)), P (k + 1) d π * σ * (P (k + 1) d π)ᴴ = σ) →
      (symPair d r0 r1 * σ).trace.re = 1 / (k : ℝ)) ∧
    (∀ σ : Op (k + 1) d, IsDensity σ → isotypicProjector lam * σ * isotypicProjector lam = σ →
      (1 / ((k + 1).choose 2 : ℝ)) *
        ∑ p ∈ (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
          (symPair d p.1 p.2 * σ).trace.re = 1 / (k : ℝ)) := by sorry

end SwapSchur
