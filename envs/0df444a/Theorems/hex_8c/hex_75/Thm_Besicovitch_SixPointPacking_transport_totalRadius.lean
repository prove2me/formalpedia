-- Prove2me | Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
-- name    : Besicovitch.SixPointPacking.transport_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:00.858954+00:00
-- url     : https://prove2.me/theorems/8c757448-cddf-5f2a-a00a-e160481edcbc
-- title:
--   Six Point Packing: transport total Radius
-- statement:
--   The Six Point Packing construction uses the transport total Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L59-L63
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L59-L63

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.transport_totalRadius (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2)) :
    (packing.transport hdistance).totalRadius = packing.totalRadius := by sorry

attribute [defeq] Besicovitch.SixPointPacking.transport_totalRadius
