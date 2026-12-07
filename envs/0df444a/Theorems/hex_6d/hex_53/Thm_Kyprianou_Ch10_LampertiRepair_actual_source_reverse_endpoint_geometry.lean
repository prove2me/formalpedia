-- Prove2me | Theorems.hex_6d.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_endpoint_geometry
-- name    : Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:36:37.013094+00:00
-- url     : https://prove2.me/theorems/6d53d685-08f9-5b74-9b5c-8e39d0930cf0
-- title:
--   The original population gives the exact reverse initial state and both terminal marks
-- statement:
--   The true positive finite bands, absorption and actual physical occupation inverse identify both operational endpoint types.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) :
    let A (w : Ω) := Clock.occupation Y.process w
    let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
    let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
    let Z (w : Ω) : Bool := !decide (e w ≠ ⊤ ∧ Y.process (e w).toNNReal w = ⊤)
    let U (t : Time) (w : Ω) :=
      let θ := Clock.inverse (A w) (t : Mass)
      if θ = ⊤ then 0 else Y.process θ.toNNReal w
    ∀ᵐ w ∂Y.law x, U 0 w = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → U t w ≠ 0 ∧ U t w ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → U t w = if Z w then 0 else ⊤) := by sorry
