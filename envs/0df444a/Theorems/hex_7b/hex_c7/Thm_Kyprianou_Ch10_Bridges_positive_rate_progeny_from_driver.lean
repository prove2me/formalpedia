-- Prove2me | Theorems.hex_7b.hex_c7.Thm_Kyprianou_Ch10_Bridges_positive_rate_progeny_from_driver
-- name    : Kyprianou.Ch10.Bridges.positive_rate_progeny_from_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:42:35.010205+00:00
-- url     : https://prove2.me/theorems/7bc770be-5848-53bb-982f-b9b5401a2daf
-- title:
--   Positive-rate total-progeny transform from the actual Lamperti lifetime law
-- statement:
--   Transfer the bounded exponential kernel across the actual law of accumulated progeny and the driving first negative passage, then use the reflected Chapter 3 first-passage identity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem Kyprianou.Ch10.Bridges.positive_rate_progeny_from_driver {ΩY ΩX : Type} [MeasurableSpace ΩY] [MeasurableSpace ΩX]
    (Y : CSBPRaw ΩY) (X : Levy.PositiveJumpPaths ΩX) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X) (hL : HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x q : Time) (hq : 0 < q)
    (hZ : AEMeasurable (Progeny.total Y.process) (Y.law x))
    (hLaw : (Y.law x).map (Progeny.total Y.process) =
      (X.law (x : ℝ)).map (Levy.firstStrictNegative X.path)) :
    (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
      Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by sorry
