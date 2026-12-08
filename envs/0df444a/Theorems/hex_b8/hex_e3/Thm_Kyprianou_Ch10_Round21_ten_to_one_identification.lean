-- Prove2me | Theorems.hex_b8.hex_e3.Thm_Kyprianou_Ch10_Round21_ten_to_one_identification
-- name    : Kyprianou.Ch10.Round21.ten_to_one_identification
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:34:31.163323+00:00
-- url     : https://prove2.me/theorems/b8e33590-c27b-5ecb-9662-d3c38e5deed0
-- title:
--   Ten to one: the identification theorem
-- statement:
--   The identification theorem of Theorem 10.1: from the branching property and the conditional Markov property, the cumulant solves its ODE and the Laplace transform is the exponential of the cumulant. This is the well-posed leaf child_certtheorem10_1_conservative with its existence quantifiers intact. The ODE witnesses are Proved in Round8.theorem10_1_cumulant_ode_solution and Round14.theorem10_1_cumulant_ode_witness_affine; the identification itself is the one step of the campaign with no structural defect, and it is last for that reason.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Ten to one: the identification theorem.  From the branching and the
conditional Markov property, the cumulant solves the ODE and the Laplace
transform is the exponential of the cumulant.  This is the well-posed
identification leaf `child_certtheorem10_1_conservative`, stated with its
existence quantifiers intact. -/

theorem Kyprianou.Ch10.Round21.ten_to_one_identification :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      ∃ (u : ℝ → Time → ℝ) (T : Mechanism.Parameters),
        Mechanism.HasCumulantODE u T ∧
        ∀ (x t theta : Time),
          laplace Y x t theta =
            expNegMass (Real.toNNReal (u (t : ℝ) theta)) (x : Mass) := by
  sorry
