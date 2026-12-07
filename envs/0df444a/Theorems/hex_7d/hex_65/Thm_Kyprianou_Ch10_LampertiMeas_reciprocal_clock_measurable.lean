-- Prove2me | Theorems.hex_7d.hex_65.Thm_Kyprianou_Ch10_LampertiMeas_reciprocal_clock_measurable
-- name    : Kyprianou.Ch10.LampertiMeas.reciprocal_clock_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:58:24.7362+00:00
-- url     : https://prove2.me/theorems/7d651166-b807-5e80-ad0e-a65f760ff38a
-- title:
--   The reciprocal Lamperti clock at a fixed time is measurable
-- statement:
--   Let $X$ be a spectrally positive Levy process (in the platform sense, with the Levy law package, in particular almost surely right-continuous paths with measurable coordinates). Then for every fixed time $t$, the reciprocal Lamperti clock $\omega \mapsto \int_0^t 1/X_s(\omega)\,ds$ (with the integrand $\mathrm{positiveReciprocal}$) is a measurable $\overline{\mathbb{R}}_{\ge 0}$-valued function of $\omega$.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability leaves for the forward direction, isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiMeas.reciprocal_clock_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (t : Time) :
    Measurable (fun ω => Clock.reciprocal X.path ω t) := by sorry
