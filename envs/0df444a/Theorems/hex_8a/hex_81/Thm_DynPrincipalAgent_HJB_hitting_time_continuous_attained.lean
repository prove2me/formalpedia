-- Prove2me | Theorems.hex_8a.hex_81.Thm_DynPrincipalAgent_HJB_hitting_time_continuous_attained
-- name    : DynPrincipalAgent.HJB.hitting_time_continuous_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:19:07.992702+00:00
-- url     : https://prove2.me/theorems/8a81bf6a-c17b-5383-a410-b9e58b3fe403
-- title:
--   A continuous path is in a closed set at its first entrance time
-- statement:
--   Let $Y=(Y_s)_{s\ge0}$ be a real-valued process, let $t\le T'$, and fix a sample point $\omega$ such that $s\mapsto Y_s(\omega)$ is continuous on $[t,T']$. Let
--
--   $$
--   \sigma(\omega)=\inf\{s\in[t,T'] : Y_s(\omega)\le 0\}\wedge T'
--   $$
--
--   be the first entrance time of $Y(\omega)$ into $(-\infty,0]$ during $[t,T']$, with the convention $\sigma=T'$ if there is no entrance. If $\sigma(\omega)<T'$, then
--
--   $$
--   Y_{\sigma(\omega)}(\omega)\le 0 .
--   $$
--
--   So a continuous path that enters a closed set before the end of the window is in that set at its first entrance time. The paper uses this tacitly whenever a quitting time or a barrier hitting time of a continuous state process is evaluated at the hitting time itself, for example to obtain $X_{\tau}=\underline L_\tau$ or $X_\tau=\overline L_\tau$ in the proof of Lemma 4.7.
--
--   **Formalization Note.** The first entrance time is Mathlib's `hittingBtwn Y (Iic 0) t T'`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, Lemma 4.7, the contract (4.13), the estimate (4.14) and its proof on pp. 42-43.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem hitting_time_continuous_attained {Ω : Type} [mΩ : MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ} {t T' : ℝ≥0} (htT : t ≤ T') {ω : Ω}
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T')) (hlt : hittingBtwn Y (Iic 0) t T' ω < T') :
    Y (hittingBtwn Y (Iic 0) t T' ω) ω ≤ 0 := by sorry
end DynPrincipalAgent.HJB
