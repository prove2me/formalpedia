-- Prove2me | Theorems.hex_bf.hex_18.Thm_QaryBPQM_lemma_13
-- name    : QaryBPQM.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:29.919267+00:00
-- url     : https://prove2.me/theorems/bf183860-471e-50ec-a394-a1611cc84f21
-- title:
--   Lemma 13 — bit-node eigen-list update
-- statement:
--   Let $q\ge2$ and let $W_1,W_2$ be symmetric $q$-ary PSCs with outputs $\psi^{(1)}_u,\psi^{(2)}_u$ and eigen lists $\lambda^{(1)},\lambda^{(2)}$. Then the bit-node combined channel $[W_1\circledast W_2](u)=W_1(u)\otimes W_2(u)$ is the pure-state channel of the product states $\psi^{(1)}_u\otimes\psi^{(2)}_u$; these form a symmetric $q$-ary PSC with eigen list
--   $$\lambda^{\circledast}_j=\frac1q\sum_{k\in[q]}\lambda^{(1)}_k\lambda^{(2)}_{j-k},$$
--   and $W_1\circledast W_2$ is isometrically equivalent to the symmetric $q$-ary PSC $W^\circledast$ with eigen list $\lambda^\circledast$ (its canonical states).
--
--   This is the bit-node half of the closed-form eigen-list recursion that drives BPQM density evolution.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - reading: "isometrically equivalent to symmetric q-ary PSC W^⊛ with Gram matrix eigen list λ^⊛" → the product states are a symmetric PSC with eigen list λ^⊛ and are isometrically equivalent (isometry on the span of the outputs) to the canonical states of λ^⊛; reason: W^⊛ is described only through its eigen list; by Lemma 7 its canonical states represent it, and the isometry is read on the output span as in Lemma 7
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 13 (PDF p. 3; proof Appendix E-B, PDF p. 14)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 13 (PDF p. 3; proof Appendix E-B, PDF p. 14): for symmetric q-ary PSCs
`W₁, W₂` with eigen lists `λ₁, λ₂`, the bit-node combined channel `W₁ ⊛ W₂ : u ↦ W₁(u) ⊗ W₂(u)` is the
pure-state channel of the product states `ψ^{(1)}_u ⊗ ψ^{(2)}_u`, which form a symmetric q-ary PSC with
eigen list `λ^⊛_j = (1/q) Σ_k λ^{(1)}_k λ^{(2)}_{j−k}`; hence `W₁ ⊛ W₂` is isometrically equivalent to
the symmetric q-ary PSC `W^⊛` with eigen list `λ^⊛` (its canonical states). -/
theorem lemma_13 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    bitComb (pureChan ψ₁) (pureChan ψ₂) = pureChan (fun u => tensorVec (ψ₁ u) (ψ₂ u)) ∧
    IsSymPSC (fun u => tensorVec (ψ₁ u) (ψ₂ u)) ∧
    HasEigenList (fun u => tensorVec (ψ₁ u) (ψ₂ u)) (bitEigen lam₁ lam₂) ∧
    IsoEquivPSC (fun u => tensorVec (ψ₁ u) (ψ₂ u)) (canonState (bitEigen lam₁ lam₂)) := by sorry

end QaryBPQM
