-- Prove2me | Theorems.hex_c3.hex_cc.Thm_DynPrincipalAgent_HJB_ito_filtration_mono
-- name    : DynPrincipalAgent.HJB.ito_filtration_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:14:45.023592+00:00
-- url     : https://prove2.me/theorems/c3cc78ab-948d-561c-bcc6-2532191fb697
-- title:
--   Itô integrals persist under a larger filtration
-- statement:
--   Let $\mathbb F\le\mathbb G$ be two filtrations, that is $\mathcal F_s\subseteq\mathcal G_s$ for every $s$. If $J$ is the Itô integral $J_u=\int_0^uH\,dW$ on $[0,T]$ with respect to $\mathbb F$, then $J$ is also the Itô integral of $H$ with respect to $\mathbb G$.
--
--   Here the Itô integral is the $L^2$ construction from simple integrands (`Peng1990.SMP.IsItoIntegral`). An $\mathbb F$-progressive, square-integrable integrand is $\mathbb G$-progressive, an $\mathbb F$-adapted process is $\mathbb G$-adapted, and every $\mathbb F$-simple integrand is a $\mathbb G$-simple integrand with the same values and elementary integrals. Together with `shifted_filtration_nested`, this lets the stochastic integral $\int Z\,dB$ of a contract on the shifted space $[t',T]$ be reused for a concatenated contract started at $t\le t'$.
-- source:
--   Itô integral (L² construction from simple integrands) is stable under enlarging the filtration; see e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, §3.2; used for the concatenated contracts in J. Zhang and Z. Zhu, arXiv:2208.06473v3, proofs of Propositions 4.1, 4.2 and Lemma 4.7.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_filtration_mono {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by sorry
end DynPrincipalAgent.HJB
