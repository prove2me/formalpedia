-- Prove2me | Theorems.hex_6b.hex_2a.Thm_ForestPersuasion_Compact_scheme_to_cfeas
-- name    : ForestPersuasion.Compact.scheme_to_cfeas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:05.56393+00:00
-- url     : https://prove2.me/theorems/6b2a0d64-0dde-4a16-9394-2b966c850037
-- title:
--   A grid-supported scheme gives a feasible compact-LP point with its value
-- statement:
--   Let $I$ be a valid instance with symmetric utility $u(S)=f(|S|)$ and let $\Sigma$ be a signaling scheme (over an arbitrary signal type) all of whose posteriors lie in the threshold grid $\Theta$ almost surely in both states. Then there are $W,Y$ such that
--
--   $$(V(\Sigma),W,Y)\ \text{is a feasible point of the compact LP},$$
--
--   where $V(\Sigma)=\mathbb E[u(S)]$ is the sender value of $\Sigma$.
--
--   The point is obtained by taking for each receiver $i$ its state $(g_i,\kappa_i)$ (the grid index of its posterior and the number of adopters among its strict descendants), for the dummy root the state (state of nature, total number of adopters), and letting $W$ and $Y$ be the probabilities, under the mixture $\mu\Pr[\cdot\mid\omega=1]+(1-\mu)\Pr[\cdot\mid\omega=0]$, of the corresponding joint events with partial child counts. This is the direction "$V^*\le$ LP optimum" of the reformulation.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, §5 (proof of Theorem 9: LP (1) implies the relaxation LP (2)), pp. 11-13; Appendix D (proof of Lemma 5), p. 22

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Definitions.hex_81.hex_96.Def_ForestPersuasion_Symmetric_Grid

namespace ForestPersuasion.Compact
open ForestPersuasion.Symmetric

/-- Every grid-supported signaling scheme yields a feasible point of the compact LP whose
objective is the sender value of the scheme. -/
theorem scheme_to_cfeas (I : Instance) {M : Type} (σ : Scheme I.val.n M)
    (hσ : GridSupported I.val.model σ) :
    ∃ W Y, CFeas I.val (value I.val.model I.utility σ) W Y := by
  sorry

end ForestPersuasion.Compact
