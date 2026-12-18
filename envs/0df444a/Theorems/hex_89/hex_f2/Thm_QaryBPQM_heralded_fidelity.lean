-- Prove2me | Theorems.hex_89.hex_f2.Thm_QaryBPQM_heralded_fidelity
-- name    : QaryBPQM.heralded_fidelity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:02.633938+00:00
-- url     : https://prove2.me/theorems/89f2e898-8488-5ec0-b429-b3504e01502a
-- title:
--   Appendix G — channel fidelity of a heralded mixture is the average fidelity
-- statement:
--   Let $q\ge2$ and let $W_H(j)=\sum_{x\in X}p_x\,W_x(j)\otimes|x\rangle\langle x|$ be a heralded mixture of symmetric $q$-ary PSCs $W_x$ over a finite alphabet $X$ with probability distribution $p$. Then
--   $$F(W_H)=\sum_{x\in X}p_x\,F(W_x)=\mathbb E_x\big[F(W_x)\big].$$
--
--   Here $F(W_H)$ is the general root-fidelity channel fidelity of the mixed outputs $W_H(j)$. The identity is the step that transfers fidelity bounds from single PSCs to heralded mixtures (Lemma 25).
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: Definition 24: components W_x on the output space of W_H → all components ψ^x share one finite output space ℂ^κ; herald register ℂ^X with its standard basis; reason: the sum Σ_x p_x W_x(j) ⊗ |x⟩⟨x| in Definition 24 requires a common space; any orthonormal herald basis is unitarily equivalent to the standard one
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Appendix G, displayed identity after Definition 24 (PDF pp. 18–19)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Appendix G, displayed identity after Definition 24 (PDF pp. 18–19): the channel
fidelity of a heralded mixture `W_H(j) = Σ_x p_x W_x(j) ⊗ |x⟩⟨x|` of symmetric q-ary PSCs is the
average of the component fidelities, `F(W_H) = Σ_{x ∈ X} p_x F(W_x)`. -/
theorem heralded_fidelity {q : ℕ} [NeZero q] (hq : 2 ≤ q) {κ X : Type} [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    chanFid (heraldOut p ψ) = ∑ x : X, p x * chanFid (pureChan (ψ x)) := by sorry

end QaryBPQM
