-- Prove2me | Theorems.hex_8b.hex_b7.Thm_Kyprianou_Ch07_Bridges_iidNegativePartRenewalAndSignedPairLaw
-- name    : Kyprianou.Ch07.Bridges.iidNegativePartRenewalAndSignedPairLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:03:04.005839+00:00
-- url     : https://prove2.me/theorems/8bb7d12e-a47a-5648-b333-050a617f5be5
-- title:
--   IID negative-part renewal process and signed next-mark pair law
-- statement:
--   The negative part of each independent signed mark has common law G. Its preceding cumulative negative sum depends on the past coordinates only, hence is independent of the fresh signed mark. This gives the renewal-process law and the signed pair law. A positive probability of a negative signed mark guarantees that the spacing law is nontrivial. The already proved monotone-walk drift theorem implies divergence of the negative-part renewal epochs.
-- source:
--   Erickson (1973), Lemmas 2–3.

import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidNegativePartRenewalAndSignedPairLaw {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0}) :
    let Z (n : Nat) (w : Omega) := max 0 (-X n w)
    let F := P.map (X 0)
    let G := P.map (Z 0)
    IsRenewalEpochProcess P Z G ∧
    (∀ᵐ w ∂P, Tendsto (fun n : Nat => renewalEpoch Z n w) atTop atTop) ∧
    (∀ n, P.map (fun w => (renewalEpoch Z n w,X n w)) =
      (P.map (renewalEpoch Z n)).prod F) := by
  sorry
