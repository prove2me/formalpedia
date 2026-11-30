-- Prove2me | Theorems.hex_8a.hex_2b.Thm_QuarticGauss390_EigenBound_gaussian_isCompact
-- name    : QuarticGauss390.EigenBound.gaussian_isCompact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:03:44.573389+00:00
-- url     : https://prove2.me/theorems/8a2b79d0-d279-52c5-8d28-527f3e2f0678
-- title:
--   The set of pure Gaussian states is compact
-- statement:
--   **Compactness of the set of pure Gaussian states.** For a CAR system $c_0,\dots,c_{2n-1}$ on $\mathcal H=\mathbb C^{2^n}$, the set
--
--   $$\mathcal G=\{\,|g\rangle\in\mathcal H:\ |g\rangle \text{ is a pure Gaussian state}\,\}$$
--
--   is compact. Here $|g\rangle$ is Gaussian (Definition 2.4) when $\langle g|g\rangle=1$ and $\tilde a_j|g\rangle=0$ for all $j$, where $\tilde a_j=\tfrac12(\tilde c_{2j}+i\tilde c_{2j+1})$ and $\tilde c_a=\sum_iO_{ai}c_i$ for some real orthogonal $O$.
--
--   The paper (p.8) uses this compactness, there derived from the product formula (2.7) exhibiting Gaussian projectors as a continuous image of $O(2n)$, to guarantee that the maximal Gaussian overlap in Lemmas 3.1–3.2 is attained and that the convex hull of Gaussian moment matrices in Proposition 3.3 is compact. Equivalently, $\mathcal G$ is the projection of the closed and bounded set of pairs $(O,g)\in O(2n)\times S(\mathcal H)$ satisfying the vacuum equations.
-- source:
--   Parekh, Improved classical optimization of fermionic Hamiltonians beyond Gaussian states, STOC 2027 submission #390, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/390.pdf, p.8, paragraph after Definition 2.4 (product formula (2.7))

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian

open Matrix

namespace QuarticGauss390.EigenBound

theorem gaussian_isCompact {n : ℕ} (C : CAR n) :
    IsCompact {g : Vec n | IsGaussian C g} := by sorry

end QuarticGauss390.EigenBound
