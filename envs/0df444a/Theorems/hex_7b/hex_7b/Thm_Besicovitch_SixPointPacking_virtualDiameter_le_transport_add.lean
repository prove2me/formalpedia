-- Prove2me | Theorems.hex_7b.hex_7b.Thm_Besicovitch_SixPointPacking_virtualDiameter_le_transport_add
-- name    : Besicovitch.SixPointPacking.virtualDiameter_le_transport_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:00.844391+00:00
-- url     : https://prove2.me/theorems/7b7ba234-ec58-5ad0-ad21-4126a3cf8221
-- title:
--   Six Point Packing: virtual Diameter le transport add
-- statement:
--   A lower perturbation of all supported distances bounds the original virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L92-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L92-L116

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

theorem Besicovitch.SixPointPacking.virtualDiameter_le_transport_add (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {eta : ℝ} (hperturb : ∀ i j : packing.support,
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) + eta) :
    packing.virtualDiameter ≤ (packing.transport hdistance).virtualDiameter + eta := by sorry
