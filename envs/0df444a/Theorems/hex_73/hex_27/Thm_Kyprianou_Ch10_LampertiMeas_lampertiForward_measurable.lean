-- Prove2me | Theorems.hex_73.hex_27.Thm_Kyprianou_Ch10_LampertiMeas_lampertiForward_measurable
-- name    : Kyprianou.Ch10.LampertiMeas.lampertiForward_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:23:54.893145+00:00
-- url     : https://prove2.me/theorems/7327476d-6312-565d-a60b-d3aa7a1ea3be
-- title:
--   The forward Lamperti path encoding is measurable for measurable killing
-- statement:
--   Let $X$ be a spectrally positive Levy process with the Levy law package and let $\mathrm{kill}$ be a measurable killing time. Then the full forward Lamperti path encoding $\omega \mapsto (t \mapsto \mathrm{lampertiForward}\, X\, \mathrm{kill}\, \omega\, t)$ is measurable into path space. This is exactly the measurability clause of the source Theorem 10.2.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability leaves for the forward direction, isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_8c.Thm_Kyprianou_Ch10_LampertiMeas_lampertiForward_coordinate_measurable
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiMeas.lampertiForward_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hk : Measurable kill) :
    Measurable (fun ω => fun t : Time => lampertiForward X kill ω t) := by sorry
