-- Prove2me | Theorems.hex_d4.hex_48.Thm_CliffordCert_Optimal_Tools_rademacher_matrix_bound
-- name    : CliffordCert.Optimal.Tools.rademacher_matrix_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:39.715178+00:00
-- url     : https://prove2.me/theorems/d448e508-5092-5e81-89e5-0974a3eb5093
-- title:
--   Operator-norm bound for Rademacher sums of orthonormal Hermitian matrices
-- statement:
--   Let $V_1,\dots,V_\ell$ be Hermitian $d\times d$ matrices that are orthonormal for the Hilbert–Schmidt inner product, $\operatorname{Tr}(V_iV_k)=\delta_{ik}$. For a sign vector $z\in\{\pm1\}^\ell$ put $M_z=\sum_i z_iV_i$. Then at most a $1/1000$ fraction of all $2^\ell$ sign vectors violate
--   $$|\langle v,M_zv\rangle|\le 12\sqrt d\,\|v\|^2\qquad\text{for all }v\in\mathbb C^d.$$
--
--   Thus a uniformly random signed combination of orthonormal Hermitian matrices has operator norm $O(\sqrt d)$, with no logarithmic factor, whatever the orthonormal family. The proof combines Hoeffding's inequality for each fixed direction (Bessel's inequality gives $\sum_i\langle v,V_iv\rangle^2\le\|v\|^4$) with a union bound over a $\tfrac14$-net of the unit sphere of $\mathbb C^d$. This is what guarantees that the perturbations in the private-coin lower bound are valid, $\varepsilon$-far states.
-- source:
--   Chen–Doosti–Sweke–Wadhwa, Distributed Quantum Property Testing with Quantum Carrier Pigeons, arXiv:2609.08864, Definition 5.5 and the high-probability normalization used in the proof of Lemma 5.9 (via Liu–Acharya), proved by a net argument

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

open Classical in
theorem Tools.rademacher_matrix_bound {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {L : Type} [Fintype L] [DecidableEq L] (V : L → Mat I) (hV : ∀ i, (V i).IsHermitian)
    (hON : ∀ i k, Matrix.trace (V i * V k) = if i = k then 1 else 0) :
    ((Finset.univ.filter fun z : L → Bool => ∃ v : I → ℂ,
        12 * Real.sqrt (Fintype.card I) * (star v ⬝ᵥ v).re <
          |(star v ⬝ᵥ ((∑ i, (if z i then (1 : ℂ) else -1) • V i) *ᵥ v)).re|).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card L / 1000 := by sorry
end CliffordCert.Optimal
