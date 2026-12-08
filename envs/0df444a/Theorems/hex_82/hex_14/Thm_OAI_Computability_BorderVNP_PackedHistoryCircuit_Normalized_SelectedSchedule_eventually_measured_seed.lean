-- Prove2me | Theorems.hex_82.hex_14.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_measured_seed
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_measured_seed
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T19:20:56.211058+00:00
-- url     : https://prove2.me/theorems/8214ce06-7ce9-53f2-887b-73cf4a4eb9b6
-- title:
--   Seed plans with uniform bounds on each stage of the history circuit
-- statement:
--   Fix a site schedule over a field, a positive shortening parameter, admissible epoch scales, a header factor and a cost multiplier $Q$. Assume that above its cutoff the schedule fits all levels, supplies the input leaves and supports enriched executions. There are three pairs of natural-number constants and an $\omega>0$ such that, for every sufficiently large $n$ and every $1\le r\le 2^{n^\omega}$, a seed plan exists for the prescribed grid depth, epoch count and number of copies.
--
--   The compiled machine satisfies the corresponding subdivision, terminal, round and count bounds. Its grid identifiers and channel widths fit the processor word. For each initial frame of size at most two, $Q$ times the compiled history circuit size plus the number of guess slots is strictly less than $rn^{92/100}$.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedHistorySeedPlan.lean#L42

import Definitions.hex_0c.hex_29.Def_BorderChosen433D03

-- OAI.Computability.BorderVNP.PackedHistorySeedPlan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)



theorem eventually_measured_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by sorry

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
