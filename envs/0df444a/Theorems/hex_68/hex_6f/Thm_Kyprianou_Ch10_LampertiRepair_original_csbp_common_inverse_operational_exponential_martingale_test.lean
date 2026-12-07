-- Prove2me | Theorems.hex_68.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_common_inverse_operational_exponential_martingale_test
-- name    : Kyprianou.Ch10.LampertiRepair.original_csbp_common_inverse_operational_exponential_martingale_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:29.763742+00:00
-- url     : https://prove2.me/theorems/686fd1ea-878b-5d29-af34-d51d0ddca100
-- title:
--   One original inverse clock gives the full family of normalized exponential tests
-- statement:
--   On the same ordered occupation stopping family for all parameters, identify the exact compensator up to both finite and infinite physical endpoints and test against every earlier stopped-history event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.original_csbp_common_inverse_operational_exponential_martingale_test {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) :
    ∃ (F : Filtration Time m) (θ : Mass → Ω → Mass)
      (hθ : ∀ a, IsStoppingTime F.rightCont (θ a)),
      (∀ a, F a = naturalPast Y a) ∧
      (∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a) ∧
      (∀ w, Monotone (fun a => θ a w)) ∧
      ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
        let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
        let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w
          else Clock.occupation Y.process w (e w).toNNReal
        let U (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
        let S (v : Time) (w : Ω) := (expNegMass q (U v w)).toReal -
          Mechanism.psi T q * ∫ s in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
            (expNegMass q (U (ENNReal.ofReal s) w)).toReal
        (∫ w in A, S a w ∂Y.law x) = ∫ w in A, S b w ∂Y.law x := by
  sorry
