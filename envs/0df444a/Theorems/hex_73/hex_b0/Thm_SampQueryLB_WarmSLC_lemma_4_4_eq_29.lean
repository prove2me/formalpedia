-- Prove2me | Theorems.hex_73.hex_b0.Thm_SampQueryLB_WarmSLC_lemma_4_4_eq_29
-- name    : SampQueryLB.WarmSLC.lemma_4_4_eq_29
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T16:11:48.624413+00:00
-- url     : https://prove2.me/theorems/73b022d6-784e-5834-8dd1-5eb9de9ff217
-- title:
--   Lemma 4.4, identity (29) — the kernel $\langle\Phi_{i,p}(x),\Phi_{i,p}(y)\rangle=n\,a_{i,p}^2\,C_i(x)C_i(y)T_i(x,y)^p$
-- statement:
--   Consider the hard family of §4.1 in block dimension $n$, with the features $\Phi_{i,p}$ of Lemma 4.3 for a source level $i$ and a degree $p$, the cutoff $C_i$, the coefficients $a_{i,p}$, and, for points $x,y$,
--
--   $$
--   T_i(x,y)=\prod_{k=i}^{h}\Big(\frac{\langle x_k,y_k\rangle}{\|x_k\|\,\|y_k\|}\Big)^{K^{k-i}}. \tag{28}
--   $$
--
--   **Statement (identity (29)).** For all points $x,y$,
--
--   $$
--   \langle\Phi_{i,p}(x),\Phi_{i,p}(y)\rangle=n\,a_{i,p}^2\,C_i(x)\,C_i(y)\,T_i(x,y)^p .
--   $$
--
--   Both sides vanish when a participating block of $x$ or $y$ vanishes.
--
--   This is the deterministic part of clause 1 of Lemma 4.4 (Covariance): the kernel of the feature map, which is the covariance kernel of the Gaussian field $\langle\Xi_{i,p},\Phi_{i,p}(\cdot)\rangle$. It is stated on its own so that it can be proved separately from the probabilistic clauses of Lemma 4.4 (Gaussianity, independence across $(i,p)$), the derivative covariance and the ancestor inequality (30).
--
--   **Formalization Note.** The objects `feat`, `aa`, `Ccut`, `Tcorr` are those of the definition `SampQueryLB_WarmSLC_HardFamily`; the statement is the corresponding conjunct of the mission's Lemma 4.4, unchanged.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 31, Lemma 4.4, identity (29) (PDF p. 34)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.WarmSLC

/-- Lemma 4.4, identity (29): the kernel of the feature map of the source–degree pair `(i, p)` is
`⟨Φ_{i,p}(x), Φ_{i,p}(y)⟩ = n a_{i,p}² C_i(x) C_i(y) T_i(x, y)^p` for all `x`, `y` (both sides
vanish when a participating block vanishes). This is the deterministic part of clause 1 of
Lemma 4.4, stated on its own. -/
theorem lemma_4_4_eq_29 (n : ℕ) (i : Lvl n) (p : Deg n) (x y : Point (dn n)) :
    ⟪feat i p x, feat i p y⟫ =
      (n : ℝ) * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by sorry

end SampQueryLB.WarmSLC
