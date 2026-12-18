-- Prove2me | Theorems.hex_5d.hex_35.Thm_IdentifyControl_KR_theorem_2_5_unif
-- name    : IdentifyControl.KR.theorem_2_5_unif
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:14:56.01349+00:00
-- url     : https://prove2.me/theorems/5d358e22-d14d-5b96-b459-900b4d4b498d
-- title:
--   Friedgut's junta theorem, uniform over $p\in[a,b]$
-- statement:
--   This is Friedgut's junta theorem (Theorem 2.5 of Khot and Regev), in the form in which it is used in the proof of their Theorem 2.6: with a core size that is uniform over the biases in a compact interval.
--
--   Let $0<a\le b<1$, $k\in\mathbb R$ and $\gamma>0$. There is a number $T=T(a,b,k,\gamma)$ such that the following holds for every bias $p\in[a,b]$, every $N$ and every family $\mathcal F$ of subsets of $[N]$. If the average sensitivity of $\mathcal F$ at bias $p$ is at most $k$,
--
--   $$
--   \mathrm{as}_p(\mathcal F)=\sum_{i\in[N]}\mathrm{Inf}_p(\mathcal F;i)\le k,
--   $$
--
--   then there are a set $C\subseteq[N]$ with $|C|\le T$ and a core family $\widehat{\mathcal F}$ with core $C$ (whether $F\in\widehat{\mathcal F}$ depends only on $F\cap C$) such that
--
--   $$
--   \mu_p(\mathcal F\,\triangle\,\widehat{\mathcal F})\le\gamma .
--   $$
--
--   Friedgut's theorem bounds the core by $c^{k/\gamma}$ with $c=c(p)$; Friedgut's bound on $c(p)$ grows only as $\min(p,1-p)\to0$, so it is bounded on $[a,b]$. Khot and Regev apply the theorem at a bias $p'\in(p,p+\varepsilon)$ chosen by the mean value theorem and then assert that the core size depends only on $p,\varepsilon,\eta$; that assertion is exactly this uniformity.
--
--   **Formalization Note** $T$ is existential rather than the explicit $c^{k/\gamma}$; no monotonicity of $\mathcal F$ is required.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Theorem 2.5 (Friedgut's theorem), p. 5, as used in the proof of Theorem 2.6, p. 6; E. Friedgut, Boolean functions with low average sensitivity depend on few coordinates, Combinatorica 18 (1998) 27-35, Theorem 1 and its p-biased version

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem theorem_2_5_unif (a b k γ : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hγ : 0 < γ) :
    ∃ T : ℕ, ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))),
      ∑ i, inflP p 𝓕 i ≤ k →
        ∃ (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))), C.card ≤ T ∧
          (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
          muP p (symmDiff 𝓕 𝓕c) ≤ γ := by sorry

end IdentifyControl.KR
