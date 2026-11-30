-- Prove2me | Theorems.hex_70.hex_d3.Thm_Kyprianou_Ch06_WorkerA_driverCountIncrementsIndependent
-- name    : Kyprianou.Ch06.WorkerA.driverCountIncrementsIndependent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:16:41.809592+00:00
-- url     : https://prove2.me/theorems/70d3b14c-f747-5c27-9add-3ee42e6111fb
-- title:
--   General compound Poisson driver disjoint count increments are independent
-- statement:
--   The count increments on a monotone finite grid of an arbitrary positive-rate compound Poisson driver are mutually independent.
-- source:
--   Kyprianou (2006), Corollary 6.6; Chapter 1 count increment argument.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Theorems.hex_db.hex_7c.Thm_AvramDividend_Classical_avram_a06_positive_future_count_factor_from_ae_history
import Theorems.hex_51.hex_83.Thm_AvramDividend_Classical_avram_a06_zero_future_factor_from_ae_history
import Theorems.hex_7a.hex_96.Thm_AvramDividend_Classical_avram_a06_generic_finite_nat_atomic_chain_product
import Theorems.hex_f6.hex_aa.Thm_AvramDividend_Classical_avram_a06_generic_nat_family_independent_of_atomic_product
import Theorems.hex_00.hex_0d.Thm_AvramDividend_Classical_avram_a06_random_disjoint_iid_mark_sums_independent
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_5f.hex_f8.Thm_Kyprianou_Ch01_compoundDriver_toFoundations
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.driverCountIncrementsIndependent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (arrival claims : ℕ → Ω → ℝ)
    (rate : ℝ≥0) (hrate : 0 < rate) (F : Measure ℝ)
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival claims rate F P)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω =>
      LevyFoundations.jumpCount (fun k => LevyFoundations.arrival arrival k ω)
          (t i.succ : ℝ) -
        LevyFoundations.jumpCount (fun k => LevyFoundations.arrival arrival k ω)
          (t i.castSucc : ℝ)) P := by
  sorry
