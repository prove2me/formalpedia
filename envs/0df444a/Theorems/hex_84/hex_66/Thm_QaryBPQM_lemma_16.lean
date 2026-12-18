-- Prove2me | Theorems.hex_84.hex_66.Thm_QaryBPQM_lemma_16
-- name    : QaryBPQM.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:10.139746+00:00
-- url     : https://prove2.me/theorems/846681ef-515f-5ed8-8549-09ad4a46ad21
-- title:
--   Lemma 16 — fidelity bounds for check-node and bit-node combining
-- statement:
--   Let $q\ge2$ and let $W_1,W_2$ be symmetric $q$-ary PSCs. Then
--   $$F(W_1\circledast W_2)\le(q-1)\,F(W_1)F(W_2),\qquad F(W_1\boxplus W_2)\le F(W_1)+F(W_2)+(q-1)\,F(W_1)F(W_2).$$
--
--   Here $F$ is the general channel fidelity of Appendix C, applied to the (mixed) outputs of the combined channels. These bounds control the Bhattacharyya-type parameter of polar and LDPC constructions on symmetric $q$-ary PSCs.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrices G(1) and G(2) which have eigen list λ1 … and λ2 …" → no eigen-list hypotheses; reason: the conclusion does not mention the eigen lists and every symmetric PSC has one, so the hypotheses exclude nothing
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 16 (PDF p. 4; proof Appendix F-A, PDF pp. 15–16)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 16 (PDF p. 4; proof Appendix F-A, PDF pp. 15–16): for symmetric q-ary
PSCs `W₁, W₂`, the bit-node and check-node combined channels satisfy
`F(W₁ ⊛ W₂) ≤ (q − 1) F(W₁) F(W₂)` and `F(W₁ ⊞ W₂) ≤ F(W₁) + F(W₂) + (q − 1) F(W₁) F(W₂)`. -/
theorem lemma_16 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂) :
    chanFid (bitComb (pureChan ψ₁) (pureChan ψ₂)) ≤
        ((q : ℝ) - 1) * chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) ∧
    chanFid (checkComb (pureChan ψ₁) (pureChan ψ₂)) ≤
        chanFid (pureChan ψ₁) + chanFid (pureChan ψ₂) +
          ((q : ℝ) - 1) * chanFid (pureChan ψ₁) * chanFid (pureChan ψ₂) := by sorry

end QaryBPQM
