-- Prove2me | Theorems.hex_c9.hex_8f.Thm_QaryBPQM_lemma_12
-- name    : QaryBPQM.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:51.366264+00:00
-- url     : https://prove2.me/theorems/c98f8d1b-6d63-5702-b75e-a4c3460798a7
-- title:
--   Lemma 12 — check-node eigen-list update
-- statement:
--   Let $q\ge2$ and let $W_1,W_2$ be symmetric $q$-ary PSCs with outputs $\psi^{(1)}_u,\psi^{(2)}_u$ and eigen lists $\lambda^{(1)},\lambda^{(2)}$. Put
--   $$p^{\boxplus}_m=\frac1{q^2}\sum_{j\in[q]}\lambda^{(1)}_{m+j}\lambda^{(2)}_{-j},\qquad \lambda^{(\boxplus,m)}_j=\frac{1}{q\,p^{\boxplus}_m}\lambda^{(1)}_{m+j}\lambda^{(2)}_{-j}.$$
--   Then $p^\boxplus$ is a probability distribution on $[q]$, and the check-node combined channel $W_1\boxplus W_2$ decomposes into the ensemble $\{p^\boxplus_m,W^\boxplus_m\}_{m\in[q]}$ of symmetric $q$-ary PSCs: there are an isometry $V$ and symmetric $q$-ary PSCs $W^\boxplus_m:l\mapsto|\phi^m_l\rangle\langle\phi^m_l|$ such that for every $l\in[q]$
--   $$V\,[W_1\boxplus W_2](l)\,V^\dagger=\sum_{m\in[q]}p^\boxplus_m\,W^\boxplus_m(l)\otimes|m\rangle\langle m| ,$$
--   and $W^\boxplus_m$ has eigen list $\lambda^{\boxplus}_m$ whenever $p^\boxplus_m>0$.
--
--   This is the check-node half of the eigen-list recursion: the output of a check node is a heralded mixture of symmetric PSCs computable from the two input eigen lists.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - reading: "W1 ⊞ W2 can be decomposed into an ensemble of symmetric q-ary PSCs {p^⊞_m, W^⊞_m}" → ∃ isometry V : ℂ^{ι1×ι2} → ℂ^{κ×[q]} and symmetric PSCs φ_m with V [W1 ⊞ W2](l) V† = Σ_m p^⊞_m |φ^m_l⟩⟨φ^m_l| ⊗ |m⟩⟨m| for every l, and p^⊞ a probability vector; reason: the decomposition is the heralded-mixture form of Definition 24 reached by an isometry (Definition 2), as in the proof (Appendix E-A) and Section III-A; the statement covers every realization of W1, W2, not only the canonical states
--   - encoding: λ^{(⊞,m)}_j = λ^{(1)}_{(m+j)} λ^{(2)}_{−j}/(q p^⊞_m) for every m → the eigen-list clause for m with p^⊞_m > 0; reason: for p^⊞_m = 0 the formula divides by zero and the component has weight zero; only undefined cases are excluded
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 12 (PDF p. 3; proof Appendix E-A, PDF pp. 12–14)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 12 (PDF p. 3; proof Appendix E-A, PDF pp. 12–14): for symmetric q-ary
PSCs `W₁, W₂` with eigen lists `λ₁, λ₂`, the check-node combined channel `W₁ ⊞ W₂` decomposes, up to
isometric equivalence, into the ensemble `{p^⊞_m, W^⊞_m}_{m ∈ [q]}` of symmetric q-ary PSCs: there are
an isometry `V` and symmetric q-ary PSCs `W^⊞_m : l ↦ |φ^m_l⟩⟨φ^m_l|` with
`V [W₁ ⊞ W₂](l) V† = Σ_m p^⊞_m W^⊞_m(l) ⊗ |m⟩⟨m|` for every `l`, where
`p^⊞_m = (1/q²) Σ_j λ^{(1)}_{m+j} λ^{(2)}_{−j}` is a probability distribution on `[q]` and, whenever
`p^⊞_m > 0`, `W^⊞_m` has eigen list `λ^{(⊞,m)}_j = λ^{(1)}_{m+j} λ^{(2)}_{−j}/(q p^⊞_m)`. -/
theorem lemma_12 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (φ : ZMod q → ZMod q → EuclideanSpace ℂ κ) (V : Matrix (κ × ZMod q) (ι₁ × ι₂) ℂ),
      Vᴴ * V = 1 ∧
      IsProbVec (checkWeight lam₁ lam₂) ∧
      (∀ m : ZMod q, IsSymPSC (φ m)) ∧
      (∀ m : ZMod q, 0 < checkWeight lam₁ lam₂ m →
        HasEigenList (φ m) (checkEigen lam₁ lam₂ m)) ∧
      ∀ l : ZMod q, V * checkComb (pureChan ψ₁) (pureChan ψ₂) l * Vᴴ =
        heraldOut (checkWeight lam₁ lam₂) φ l := by sorry

end QaryBPQM
