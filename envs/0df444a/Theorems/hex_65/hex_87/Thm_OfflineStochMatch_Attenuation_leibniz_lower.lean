-- Prove2me | Theorems.hex_65.hex_87.Thm_OfflineStochMatch_Attenuation_leibniz_lower
-- name    : OfflineStochMatch.Attenuation.leibniz_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:01.954621+00:00
-- url     : https://prove2.me/theorems/6587982a-3df2-5fe1-8589-42a98cb0a792
-- title:
--   Leibniz rule for $\int_s^b g(s,x)\,dx$ with a moving lower limit
-- statement:
--   Let $g,g'\colon\mathbb R\times\mathbb R\to\mathbb R$ be jointly continuous, and suppose that for every $x$ the map $s\mapsto g(s,x)$ is differentiable with derivative $g'(s,x)$ everywhere. Then for every $b,s_0\in\mathbb R$ the function
--
--   $$H(s)=\int_s^b g(s,x)\,dx$$
--
--   is differentiable at $s_0$, with
--
--   $$H'(s_0)=-g(s_0,s_0)+\int_{s_0}^b \partial_s g(s_0,x)\,dx .$$
--
--   This is the Leibniz integral rule when the parameter appears both in the integrand and in the lower limit of integration. It is used to differentiate the time-dependent potential $\int_s^1 S_s(x)\,dx$ in the sub-solution (Dynkin) argument for the integrated side-probability bound `side_int_own`.
--
--   **Formalization Note** Integrals are oriented interval integrals, so $b<s_0$ is allowed.
-- source:
--   Standard Leibniz integral rule (e.g. Rudin, Principles of Mathematical Analysis, Thm 9.42, combined with the fundamental theorem of calculus); auxiliary analytic lemma for the proof of side_int_own (Brubach et al., arXiv:2106.06892v3, §3.2)

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem leibniz_lower (g g' : ℝ → ℝ → ℝ) (b s0 : ℝ)
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hg' : Continuous (fun q : ℝ × ℝ => g' q.1 q.2))
    (hd : ∀ s x, HasDerivAt (fun s => g s x) (g' s x) s) :
    HasDerivAt (fun s => ∫ x in s..b, g s x) (-g s0 s0 + ∫ x in s0..b, g' s0 x) s0 := by sorry

end OfflineStochMatch.Attenuation
