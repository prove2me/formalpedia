-- Prove2me | Theorems.hex_c3.hex_b7.Thm_IdentifyControl_KR_theorem_2_3_deriv
-- name    : IdentifyControl.KR.theorem_2_3_deriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:14:51.273193+00:00
-- url     : https://prove2.me/theorems/c3b7b03b-d0d1-5294-93d0-cb552a81e2d6
-- title:
--   Russo–Margulis: $\frac{d}{dp}\mu_p(\mathcal F)=\mathrm{as}_p(\mathcal F)$
-- statement:
--   This is the derivative formula of the Russo–Margulis theorem (Theorem 2.3 of Khot and Regev).
--
--   Let $\mathcal F$ be a monotone family of subsets of $[N]$: if $F\in\mathcal F$ and $F\subseteq G$, then $G\in\mathcal F$. Let $0<p<1$. Then the map $q\mapsto\mu_q(\mathcal F)$ is differentiable at $p$, and its derivative is the average sensitivity of $\mathcal F$ at bias $p$:
--
--   $$
--   \frac{d\mu_q(\mathcal F)}{dq}\Big|_{q=p}=\mathrm{as}_p(\mathcal F)=\sum_{i\in[N]}\mathrm{Inf}_p(\mathcal F;i).
--   $$
--
--   Here $\mu_q(\mathcal F)=\sum_{F\in\mathcal F}q^{|F|}(1-q)^{N-|F|}$ and $\mathrm{Inf}_p(\mathcal F;i)$ is the $\mu_p$-measure of the sets $F$ for which exactly one of $F\cup\{i\}$, $F\setminus\{i\}$ lies in $\mathcal F$.
--
--   Together with the mean value theorem, this formula turns the bounded range $[0,1]$ of $q\mapsto\mu_q(\mathcal F)$ into a bias with small average sensitivity, which is how Khot and Regev derive Theorem 2.6.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Theorem 2.3 (Russo-Margulis), p. 5; Russo 1982 / Margulis 1974

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem theorem_2_3_deriv {N : ℕ} (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => muP q 𝓕) (∑ i, inflP p 𝓕 i) p := by sorry

end IdentifyControl.KR
