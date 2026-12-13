-- Prove2me | Theorems.hex_57.hex_2b.Thm_VSPSqrt_lemma_3_5
-- name    : VSPSqrt.lemma_3_5
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:40:00.894265+00:00
-- url     : https://prove2.me/theorems/572bcffd-3bbd-598c-977a-fddac85bccc5
-- title:
--   Lemma 3.5 — Gaussian bridge
-- statement:
--   Let $n\ge4$ be even and $k\ge1$. Let $P$ be a deterministic measurable protocol on inputs $(x,H)\in S^{n-1}\times\{\text{subspaces}\}$ of cost at most $d$, whose output is constant on each leaf. Let $\psi=+1$ when $P$ outputs "$x\in H$" and $\psi=-1$ otherwise. Then
--   $$\bigl|\mathbb E_{\mu_0}[\psi K_k]\bigr|\le\frac{(2e\sqrt6)^k}{k!\,n^{k/2}}\,\mathcal B_k(d).$$
--
--   This transfers the Gaussian complete-partition bound to the sphere.
--
--   **Formalization Note.** The inequality is stated in $[0,\infty]$, since $\mathcal B_k(d)$ is an extended supremum. Determinism is encoded by trivial randomness.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 3.3, Lemma 3.5, eq. (3.14), p. 10

import Mathlib
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_3_5 (n k d : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k)
    (P : Protocol Unit (Sphere n) (Submodule ℝ (Vec n)))
    (hP : P.IsMeasurable) (hcost : P.cost ≤ d) (hout : P.OutputInTranscript) :
    ENNReal.ofReal
        |∫ q, (if P.run () q.1 q.2 then (1 : ℝ) else -1) * Kk n k q.1 q.2 ∂(mu0 n)| ≤
      ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 6) ^ k /
          ((k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2))) * partitionBound n k d := by sorry
end VSPSqrt
