-- Prove2me | Theorems.hex_b9.hex_a6.Thm_ForestPersuasion_Symmetric_lp2_realizable
-- name    : ForestPersuasion.Symmetric.lp2_realizable
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:11.386502+00:00
-- url     : https://prove2.me/theorems/b9a6b3f0-9015-5d8c-b3c0-fe53a3820b55
-- title:
--   Every feasible solution of LP (2) is realized by a signaling scheme
-- statement:
--   Let $I$ be a valid model: a forest hierarchy on receivers $1,\dots,n$, a prior $0<\mu<1$ on the state $\omega\in\{0,1\}$, and receiver payoffs with $v_i(1,1)\ge v_i(1,0)$ and $v_i(0,1)<v_i(0,0)$. Let $f:\{0,\dots,n\}\to\mathbb R_{\ge0}$ and consider the symmetric sender utility $u(S)=f(|S|)$. Let $X=(X(\omega,\ell))$ be a feasible solution of the relaxation LP (2): its variables are indexed by a state $\omega$ and a vector $\ell\in\Theta^n$ of grid posteriors, and it satisfies the normalization rows $\sum_\ell X(\omega,\ell)=1$, the marginal martingale rows of each receiver $i$ conditioned on its own grid value $\ell_i=q$ and on the number $k_i(\ell)$ of adopters strictly below $i$, and the edge rows linking a child $i$ with its parent $j$ under the same conditioning. Then there is a signaling scheme $\Sigma$ (over some signal type) with
--
--   $$V(\Sigma)=\sum_{\ell}u\bigl(A(\ell)\bigr)\bigl(\mu X(1,\ell)+(1-\mu)X(0,\ell)\bigr),$$
--
--   where $A(\ell)$ is the set of receivers adopting under the grid profile $\ell$ and $V(\Sigma)$ is the expected sender utility of $\Sigma$.
--
--   Together with the inclusion of the LP (1) feasible region in that of LP (2), this shows that the relaxation LP (2) has the same optimum as LP (1), which is the key step of the weakly polynomial-time algorithm of Theorem 9. Unlike the instance-level compact LP results, this statement is for an arbitrary real-valued model.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, §5, proof of Theorem 9 (tightness of the relaxation LP (2): the recursive construction of $X'$), pp. 12-13

import Mathlib
import Definitions.hex_59.hex_2d.Def_ForestPersuasion_Symmetric_LPs

open scoped NNReal ENNReal

namespace ForestPersuasion.Symmetric

/-- Tightness of LP (2) (PDF pp. 12–13): every feasible solution of the relaxation LP (2) is
realized by a signaling scheme whose sender value equals the LP objective. -/
theorem lp2_realizable {n : ℕ} (I : Model n) (hI : I.Valid) (f : Fin (n + 1) → ℝ≥0)
    (X : Weights I) (hX : LP2Feasible I X) :
    ∃ (M : Type) (σ : Scheme n M), value I (symmetricUtility f) σ =
      objective I (symmetricUtility f) X := by
  sorry

end ForestPersuasion.Symmetric
