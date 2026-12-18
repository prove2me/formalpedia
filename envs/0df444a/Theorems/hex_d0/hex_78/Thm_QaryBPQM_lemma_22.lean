-- Prove2me | Theorems.hex_d0.hex_78.Thm_QaryBPQM_lemma_22
-- name    : QaryBPQM.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:46.455338+00:00
-- url     : https://prove2.me/theorems/d078fdbb-949f-5f52-9629-3130f41ed9ac
-- title:
--   Lemma 22 — fidelity of combined channels for the one-parameter eigen lists
-- statement:
--   Let $q\ge2$ and let $W_1,W_2$ be symmetric $q$-ary PSCs with eigen lists
--   $$\lambda^{(i)}=\Big[\lambda^{(i)}_0,\ \tfrac{q-\lambda^{(i)}_0}{q-1},\ \dots,\ \tfrac{q-\lambda^{(i)}_0}{q-1}\Big],\qquad i=1,2 .$$
--   Then
--   $$F(W_1\circledast W_2)=F(W_1)F(W_2),\qquad F(W_1\boxplus W_2)\le F(W_1)+F(W_2)-F(W_1)F(W_2).$$
--
--   The parameters range over the whole admissible interval $0\le\lambda^{(i)}_0\le q$ (forced by nonnegativity of the eigen list). This one-parameter family is the channel model used in the paper's polar-code and LDPC density-evolution experiments.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: eigen list [λ0, (q−λ0)/(q−1), …] with λ0 implicitly in [0, q] → parameters a1, a2 : ℝ with HasEigenList ψ_i (fun j => if j = 0 then a_i else (q − a_i)/(q − 1)); no separate range hypothesis; reason: nonnegativity of the eigen list of a PSC already forces 0 ≤ a_i ≤ q, so a range hypothesis would be redundant; the whole range, including λ0 < 1 where the printed proof's F = (λ0 − 1)/(q − 1) is negative, is kept
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 22 (Appendix F-B, PDF pp. 16–18)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 22 (Appendix F-B, PDF pp. 16–18): for symmetric q-ary PSCs `W₁, W₂` with
eigen lists `λ^{(i)} = [λ^{(i)}_0, (q−λ^{(i)}_0)/(q−1), …, (q−λ^{(i)}_0)/(q−1)]`,
`F(W₁ ⊛ W₂) = F(W₁) F(W₂)` and `F(W₁ ⊞ W₂) ≤ F(W₁) + F(W₂) − F(W₁) F(W₂)`. -/
theorem lemma_22 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂) (a₁ a₂ : ℝ)
    (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ (fun j => if j = 0 then a₁ else ((q : ℝ) - a₁) / ((q : ℝ) - 1)))
    (hlam₂ : HasEigenList ψ₂ (fun j => if j = 0 then a₂ else ((q : ℝ) - a₂) / ((q : ℝ) - 1))) :
    chanFid (bitComb (pureChan ψ₁) (pureChan ψ₂)) =
        chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) ∧
    chanFid (checkComb (pureChan ψ₁) (pureChan ψ₂)) ≤
        chanFid (pureChan ψ₁) + chanFid (pureChan ψ₂) -
          chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) := by sorry

end QaryBPQM
