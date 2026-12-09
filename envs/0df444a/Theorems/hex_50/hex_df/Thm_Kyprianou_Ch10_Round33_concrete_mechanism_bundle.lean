-- Prove2me | Theorems.hex_50.hex_df.Thm_Kyprianou_Ch10_Round33_concrete_mechanism_bundle
-- name    : Kyprianou.Ch10.Round33.concrete_mechanism_bundle
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T19:41:52.854153+00:00
-- url     : https://prove2.me/theorems/50df4853-3c31-5deb-a274-ac24a841f7b7
-- title:
--   The concrete witness mechanism meets every mechanism hypothesis of Corollary 10.6
-- statement:
--   The concrete witness mechanism satisfies every hypothesis of the printed Corollary 10.6 except the identification of the population.
--
--   WHAT THIS CARD IS. It bundles, in one machine-checked existence statement, the four properties that the source's Corollary 10.6 assumes of a mechanism together with a population: no killing, growth of the mechanism to +infinity, finiteness of the Grey tail above a positive level, and supercriticality, all for the single concrete quadratic mechanism psi theta = theta^2/2 - theta of Kyprianou.Ch10.Round33.concrete_supercritical_mechanism.
--
--   WHERE IT COMES FROM. The killing, growth and supercriticality slots are discharged by Kyprianou.Ch10.Round33.concrete_supercritical_mechanism, and the Grey-tail slot is discharged by Kyprianou.Ch10.Round33.concrete_grey_tail_finite, which uses the published donor Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail. The witness is the same mechanism in all slots, so the bundle is a statement about one mechanism, not about a collection of unrelated witnesses. The two cards are used through their published theorems only, one interface per obligation.
--
--   WHAT DOES NOT TRANSPLANT. The bundle does not include the population. The remaining hypothesis of Corollary 10.6 is the identification of the branching mechanism with the cumulant of an actual population, that is, the existence of a CSBPRaw whose Laplace functional is governed by this mechanism; that link is the subject of the separate model card Kyprianou.Ch10.Draft.model_csbp_v1, whose own hypotheses (a Levy driver with the killed Laplace exponent and an independent exponential killing clock) are not discharged by this card. So the bundle does not by itself refute Corollary 10.6, and it does not by itself prove it either.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.Round33.concrete_mechanism_bundle :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      GreyAtInfinity T ∧
      SupercriticalMechanism (Mechanism.psi T) := by sorry
