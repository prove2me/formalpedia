-- Prove2me | Theorems.hex_b9.hex_34.Thm_VSPSqrt_lemma_6_2
-- name    : VSPSqrt.lemma_6_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:42:05.347549+00:00
-- url     : https://prove2.me/theorems/b934ab67-ca6e-518f-8fa6-ab65e592873f
-- title:
--   Lemma 6.2 — one Gaussian slot
-- statement:
--   Let $D$ be a real tensor with slots $0,1,\dots,b$, where $b\ge1$, and let $g$ be standard Gaussian in slot $0$. Put $Z(g)=\|D(g,\cdot)\|_{\rm inj}$, the injective norm of the partial evaluation over slots $1,\dots,b$. For $I\subseteq[b]$, $Q_I$ keeps each slot in $I$ as a singleton and joins all remaining slots, including $0$, into one block. For every $p\ge2$,
--   $$p^b\|Z\|_p^2\le(b^2+1)\sum_{I\subseteq[b]}b^{|I|-b}\,p^{|I|+1}\,\|D\|_{Q_I}^2 .$$
--
--   This bounds the cost of one remaining Gaussian argument in Lemma 6.3.
--
--   **Formalization Note.** $Z$ is the partial supremum $\varphi_T$ of the tensor file with $T=\{1,\dots,b\}$.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Lemma 6.2, eq. (6.2), p. 18 (adapted from Aden-Ali 2025)

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_6_2 {b : ℕ} (hb : 1 ≤ b) {N : Fin (b + 1) → ℕ} (D : Tensor ℝ (b + 1) N)
    (p : ℝ) (hp : 2 ≤ p) :
    ENNReal.ofReal (p ^ b) *
        eLpNorm (partialSup D (Finset.univ.erase 0)) (ENNReal.ofReal p) (slotLaw N) ^ 2 ≤
      ENNReal.ofReal (((b : ℝ) ^ 2 + 1) *
        ∑ I ∈ (Finset.univ.erase (0 : Fin (b + 1))).powerset,
          (b : ℝ) ^ ((I.card : ℝ) - b) * p ^ (I.card + 1) * partNorm D (slotBlocks I) ^ 2) := by sorry
end VSPSqrt
