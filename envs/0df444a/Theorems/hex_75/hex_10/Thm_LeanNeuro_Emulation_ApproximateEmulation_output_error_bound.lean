-- Prove2me | Theorems.hex_75.hex_10.Thm_LeanNeuro_Emulation_ApproximateEmulation_output_error_bound
-- name    : LeanNeuro.Emulation.ApproximateEmulation.output_error_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:15.0137+00:00
-- url     : https://prove2.me/theorems/751048f2-3f7e-5a78-8641-735a40198adf
-- title:
--   Transferring finite-horizon emulation error to observable outputs
-- statement:
--   Let $E$ encode the source in a metric target system and suppose each common input increases the state comparison error to at most $L$ times the old error plus $\epsilon$, where $L,\epsilon\ge0$. Suppose the target observable is $c$-Lipschitz for $c\ge0$ and agrees with the source observable on encoded states. For initial state error $b_0$, set $b_{k+1}=Lb_k+\epsilon$. After the same $n$ inputs, the two observed outputs satisfy
--
--   $$d_{\mathrm{out}}(y_{\mathrm{target}},y_{\mathrm{source}})\le c b_n.$$
--
--   The Lipschitz assumption is explicit: an error bound on state alone does not certify a threshold readout.
-- source:
--   https://github.com/yasufumi-nakata/LeanNeuro/blob/aad22db00bf62187b5485c3b6ce523c950db1301/LeanNeuro/Emulation/Approximate.lean#L143-L153

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels

namespace LeanNeuro.Emulation.ApproximateEmulation
open LeanNeuro.Dynamics
universe u₁ u₂ v w
variable {SourceState : Type u₁} {TargetState : Type u₂} {Input : Type v} {Output : Type w} [MetricSpace TargetState]
variable {source : DiscreteSystem SourceState Input Output} {target : DiscreteSystem TargetState Input Output}

theorem output_error_bound [MetricSpace Output]
    (emulation : ApproximateEmulation source target) (outputFactor : ℝ)
    (outputFactor_nonneg : 0 ≤ outputFactor)
    (observe_lipschitz : ∀ first second,
      dist (target.observe first) (target.observe second) ≤ outputFactor * dist first second)
    (observe_encode : ∀ state, target.observe (emulation.encode state) = source.observe state)
    (sourceInitial : SourceState) (targetInitial : TargetState) (inputs : List Input) :
    dist (target.observe (target.run targetInitial inputs))
      (source.observe (source.run sourceInitial inputs)) ≤
        outputFactor * errorBudget emulation.amplification emulation.perStepError inputs.length
          (dist targetInitial (emulation.encode sourceInitial)) := by sorry
end LeanNeuro.Emulation.ApproximateEmulation
