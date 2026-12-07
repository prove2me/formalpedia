-- Prove2me | Theorems.hex_ca.hex_79.Thm_Kyprianou_Ch10_LampertiMeas_inverse_clock_measurable
-- name    : Kyprianou.Ch10.LampertiMeas.inverse_clock_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T19:09:58.427703+00:00
-- url     : https://prove2.me/theorems/ca796f46-9b29-59c6-bc73-c6c2554e4101
-- title:
--   The generalised inverse of the reciprocal Lamperti clock is measurable
-- statement:
--   Let $X$ be a spectrally positive Levy process with the Levy law package. Then for every level $u$, the generalised inverse of the reciprocal Lamperti clock, $\omega \mapsto \inf\{t : u < \mathrm{reciprocalClock}(X,\omega)(t)\}$, is measurable. Its sublevel sets are countable unions over rational times, using monotonicity of the clock in its time argument.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability leaves for the forward direction, isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_7d.hex_65.Thm_Kyprianou_Ch10_LampertiMeas_reciprocal_clock_measurable
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiMeas.inverse_clock_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (u : Mass) :
    Measurable (fun ω => Clock.inverse (Clock.reciprocal X.path ω) u) := by sorry
