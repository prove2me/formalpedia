-- Prove2me | Theorems.hex_4c.hex_58.Thm_DisjointSubsys_lemma_1
-- name    : DisjointSubsys.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:06:14.801137+00:00
-- url     : https://prove2.me/theorems/4c58107a-b73c-544e-921d-bd3f86b64f27
-- title:
--   Lemma 1 (corrected: $d_I$ read as $D_I$) — $\sum_{t'=1}^t c_I(t')(q/(q^2+1))^{2t'}\le1/D_I$
-- statement:
--   **Lemma 1.** For every local dimension $q\ge2$, every contiguous interval $I$ of $n_I\ge1$ qudits with Hilbert space dimension $D_I=q^{n_I}$, and every $t\ge1$,
--   $$\sum_{t'=1}^{t}c_I(t')\Big(\frac{q}{q^2+1}\Big)^{2t'}\le\frac1{D_I},$$
--   where $c_I(t')=\frac{n_I}{2t'}\binom{2t'}{t'-n_I/2}$ is the collision count of Eq. (3.4).
--
--   Differences from the source:
--   - correction: 'd_I is the total Hilbert space dimension of the qudits in the contiguous interval I' → D_I = q^{n_I} in the bound; reason: typo: the displayed bound (3.6) is written with D_I and d_I appears nowhere else; Eq. (3.5) and the proof of Lemma 2 use the inverse dimension of the interval
--   - reading: c_I(t') 'the number of intersections of two random walkers at a time step t′' → c_I(t') given by the formula (3.4); reason: the paper gives c_I(t') explicitly in (3.4) (p. 23); the random-walk description is not otherwise defined
--   - reading: binom(2t′, t′ − n_I/2) for odd n_I (non-integer lower index) → 0 for odd n_I (and for t′ < n_I/2); reason: the binomial coefficient is 0 outside {0,…,2t′}; for odd n_I the lower index is not an integer, so the odd case of the lemma reduces to 0 ≤ 1/D_I
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Lemma 1, p. 23

import Mathlib
import Definitions.hex_13.hex_9a.Def_DisjointSubsys_Collision

noncomputable section

namespace DisjointSubsys

/-- **Lemma 1** (arXiv:2609.00126v1, p. 23, Eq. (3.6)). For a contiguous interval `I` of
`n_I ≥ 1` qudits of local dimension `q ≥ 2`, with `D_I = q^{n_I}` and `c_I(t')` of Eq. (3.4),
`Σ_{t'=1}^{t} c_I(t') (q/(q²+1))^{2t'} ≤ 1/D_I` for every depth `t ≥ 1`. -/
theorem lemma_1 (q nI t : ℕ) (hq : 2 ≤ q) (hnI : 1 ≤ nI) (ht : 1 ≤ t) :
    ∑ t' ∈ Finset.Icc 1 t, collisionCount nI t' * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (2 * t') ≤
      1 / (q : ℝ) ^ nI := by sorry

end DisjointSubsys
