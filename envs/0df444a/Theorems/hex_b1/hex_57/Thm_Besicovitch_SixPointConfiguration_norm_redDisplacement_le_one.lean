-- Prove2me | Theorems.hex_b1.hex_57.Thm_Besicovitch_SixPointConfiguration_norm_redDisplacement_le_one
-- name    : Besicovitch.SixPointConfiguration.norm_redDisplacement_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:04.19902+00:00
-- url     : https://prove2.me/theorems/b1577357-5db0-5576-a382-fafb65d462de
-- title:
--   Six Point Configuration: norm red Displacement le one
-- statement:
--   Red child displacements have norm at most one.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L48-L52
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L48-L52

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration

theorem Besicovitch.SixPointConfiguration.norm_redDisplacement_le_one {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) {label : SixPointLabel} (hlabel : label ≠ .root) :
    ‖configuration.redDisplacement label‖ ≤ 1 := by sorry
