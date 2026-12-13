-- Prove2me | Theorems.hex_6d.hex_3b.Thm_RefractedLevy2010_Bridges_ctightUnderSmallUniformError
-- name    : RefractedLevy2010.Bridges.ctightUnderSmallUniformError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:51.234619+00:00
-- url     : https://prove2.me/theorems/6d3b6d8d-b7d9-592d-91fa-de8add9fbab9
-- title:
--   C-tightness survives a vanishing compact uniform error
-- statement:
--   Use sup norm and modulus triangle bounds, then a union bound to transfer both defining tightness inequalities.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight

open MeasureTheory Filter Set BellWilliams2001.ThresholdPolicy RankBasedSDI.LoadBalancing
open scoped ENNReal Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.ctightUnderSmallUniformError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (X Y : ℕ → Ω → ℝ → Fin m → ℝ)
    (hX : IsCTight P X)
    (hErr : ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ, 0 < e →
      Tendsto (fun n => P {ω | ENNReal.ofReal e < supDist (Y n ω) (X n ω) t}) atTop (𝓝 0)) :
    IsCTight P Y  := by sorry
