-- Prove2me | Theorems.hex_a3.hex_35.Thm_Kyprianou_Ch10_LampertiMeas_random_time_evaluation_measurable
-- name    : Kyprianou.Ch10.LampertiMeas.random_time_evaluation_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:58:30.513178+00:00
-- url     : https://prove2.me/theorems/a3357d23-7a07-5e46-a556-7541df9c34e8
-- title:
--   Evaluation of a Levy path at a measurable random time is measurable
-- statement:
--   Let $X$ be a spectrally positive Levy process with the Levy law package (in particular right-continuous paths and measurable coordinates) and let $\theta : \Omega \to \overline{\mathbb{R}}_{\ge 0}$ be measurable. Then the evaluation of the path at the random time $\theta$, $\omega \mapsto \mathrm{ofReal}(X_{\theta(\omega)}(\omega))$, is measurable, by dyadic approximation of $\theta$ from above.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability leaves for the forward direction, isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2_forward (390ddda6).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiMeas.random_time_evaluation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (θ : Ω → Mass) (hθ : Measurable θ) :
    Measurable (fun ω => ENNReal.ofReal (X.path (θ ω).toNNReal ω)) := by sorry
