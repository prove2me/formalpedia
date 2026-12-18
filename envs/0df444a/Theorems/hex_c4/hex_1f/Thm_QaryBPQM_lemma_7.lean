-- Prove2me | Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7
-- name    : QaryBPQM.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:26.882161+00:00
-- url     : https://prove2.me/theorems/c41f2a8b-2116-55e3-b7e6-ca67a79069dc
-- title:
--   Lemma 7 — a symmetric PSC is determined up to isometry by its eigen list
-- statement:
--   Let $q\ge2$.
--
--   1. For every list $\lambda$ with $\lambda_j\ge0$ and $\sum_j\lambda_j=q$, the canonical states of Eq. (1),
--   $$|\psi_u\rangle=\frac1{\sqrt q}\sum_{j\in[q]}\sqrt{\lambda_j}\,\omega^{-uj}|v_j\rangle ,$$
--   are the outputs of a symmetric $q$-ary PSC whose eigen list is $\lambda$.
--   2. If $\{\psi_u\}$ and $\{\psi'_u\}$ are the outputs of two symmetric $q$-ary PSCs, possibly on output spaces of different dimensions, with the same eigen list $\lambda$, then $\lambda$ is nonnegative and sums to $q$, the two channels are isometrically equivalent, and both are isometrically equivalent to the canonical states of $\lambda$.
--
--   Thus all symmetric $q$-ary PSCs are determined, up to isometric equivalence, by their eigen list, which justifies working with the canonical states of Eq. (1).
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - reading: "determined (up to isometric equivalence) by their eigen list λ" (Definition 2: W'(j) = V W(j) V† for an isometry V) → (a) canonical states realize every admissible list; (b) equal eigen lists give a linear isometry from the span of the outputs ψ_u into the other output space with V ψ_u = ψ'_u, and likewise to the canonical states; reason: when the output spaces have different dimensions an isometry of the whole space need not exist in the needed direction; the proof (Appendix B-C) builds V on the outputs, and W(j) is supported on their span
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 7 (PDF p. 2; proof Appendix B-C, PDF p. 8)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 7 (PDF p. 2; proof Appendix B-C, PDF p. 8): symmetric q-ary pure-state
channels are determined up to isometric equivalence by their eigen list.

(a) For every admissible list `λ` (nonnegative, summing to `q`), the canonical states of Eq. (1)
form a symmetric q-ary PSC whose eigen list is `λ`.
(b) If `ψ` and `ψ'` are symmetric q-ary PSCs (on possibly different output spaces) with the same
eigen list `λ`, then `λ` is admissible, `ψ` and `ψ'` are isometrically equivalent, and `ψ` is
isometrically equivalent to the canonical states of `λ`. -/
theorem lemma_7 {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ lam : ZMod q → ℝ, IsEigenListVec lam →
      IsSymPSC (canonState lam) ∧ HasEigenList (canonState lam) lam) ∧
    (∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (ψ : ZMod q → EuclideanSpace ℂ ι)
      (ψ' : ZMod q → EuclideanSpace ℂ ι') (lam : ZMod q → ℝ),
      IsSymPSC ψ → IsSymPSC ψ' → HasEigenList ψ lam → HasEigenList ψ' lam →
      IsEigenListVec lam ∧ IsoEquivPSC ψ ψ' ∧ IsoEquivPSC ψ (canonState lam)) := by sorry

end QaryBPQM
