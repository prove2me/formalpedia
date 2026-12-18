-- Prove2me | Theorems.hex_79.hex_99.Thm_IdentifyControl_KR_theorem_2_3_mono
-- name    : IdentifyControl.KR.theorem_2_3_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:51:51.720542+00:00
-- url     : https://prove2.me/theorems/79991d52-666a-55a3-bd96-2c3df7294618
-- title:
--   Russo–Margulis (Khot–Regev Theorem 2.3): $\mu_p$ of a monotone family is non-decreasing in $p$
-- statement:
--   This is the monotonicity part of the Russo–Margulis theorem (Theorem 2.3 of Khot and Regev).
--
--   Let $S$ be a finite set and $\mathcal H$ a family that is monotone within $S$: if $F\in\mathcal H$ and $F\subseteq G\subseteq S$, then $G\in\mathcal H$. Then for $0\le p\le q\le1$,
--
--   $$
--   \mu^S_p(\mathcal H)\le\mu^S_q(\mathcal H).
--   $$
--
--   The source states that $\mu_p(\mathcal F)$ is non-decreasing and differentiable in $p$ with derivative $\mathrm{as}_p(\mathcal F)$. Only monotonicity is used in the proof of Lemma 4.1, where it moves the measure bounds to a common bias.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.2.1, Theorem 2.3 (p. 5), monotonicity part

import Mathlib
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem theorem_2_3_mono {α : Type} [DecidableEq α] (S : Finset α) (𝓗 : Finset (Finset α))
    (hmono : ∀ F ∈ 𝓗, ∀ G, G ⊆ S → F ⊆ G → G ∈ 𝓗) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    muS p S 𝓗 ≤ muS q S 𝓗 := by sorry

end IdentifyControl.KR
