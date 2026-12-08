-- Prove2me | Theorems.hex_d7.hex_ed.Thm_DynPrincipalAgent_HJB_hitting_time_optional_version
-- name    : DynPrincipalAgent.HJB.hitting_time_optional_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:57:23.399081+00:00
-- url     : https://prove2.me/theorems/d7edca03-deec-5476-8c84-a665223799ea
-- title:
--   Hitting times of adapted processes have optional-time versions
-- statement:
--   Let $(\mathcal F_s)_{s\ge0}$ be a filtration, let $Y$ be an $\mathbb F$-adapted real process, and let $t\le T$. Then there is a random time $\tau$ with values in $[t,T]$ such that:
--
--   1. $\tau$ is an optional time: $\{\tau<s\}\in\mathcal F_s$ for every $s\ge0$;
--   2. on every path $s\mapsto Y_s(\omega)$ that is continuous on $[t,T]$, $\tau$ coincides with the first entrance time
--   $$
--   \tau(\omega)=\inf\{s\in[t,T]:Y_s(\omega)\le0\}\wedge T .
--   $$
--
--   The quitting times of the paper are first entrance times of this kind. Examples are $\tau^{\theta;t,x,\eta,Z}=\inf\{s\ge t:\mathcal X_s=\underline L^\theta_s\}\wedge T$ in (3.9), the stopping times $\tau^\delta$ in Lemma 4.7 and $\overline\tau,\underline\tau$ in (4.15), and $\tau_{i+1}$ in (5.8). The paper treats them as stopping times, $\tau\in\mathcal T_t$. Here the filtration is not completed and the paths are continuous only almost surely, so the first entrance time itself need not be measurable in the required sense. This lemma supplies an optional time that agrees with it on all continuous paths, and hence almost surely.
--
--   **Formalization Note.** $\tau(\omega)$ is the infimum of the rational $r\in[t,T]$ such that, for every $k$, $Y_q(\omega)<1/(k+1)$ for some rational $q\in[t,r]$ (together with $q=t$ and $q=r$), and $\tau=T$ when there is none. This definition uses only countably many coordinates of $Y$ before each time.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (3.4), (3.9) (quitting times as stopping times in T_t), Lemma 4.7, (4.15), (5.8).

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem hitting_time_optional_version {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted 𝓕 Y) {t T : ℝ≥0} (htT : t ≤ T) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) ∧ (∀ ω, t ≤ τ ω ∧ τ ω ≤ T) ∧
      ∀ ω, ContinuousOn (fun s => Y s ω) (Icc t T) → τ ω = hittingBtwn Y (Iic 0) t T ω := by sorry
end DynPrincipalAgent.HJB
