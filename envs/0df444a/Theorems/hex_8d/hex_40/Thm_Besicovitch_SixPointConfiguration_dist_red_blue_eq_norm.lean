-- Prove2me | Theorems.hex_8d.hex_40.Thm_Besicovitch_SixPointConfiguration_dist_red_blue_eq_norm
-- name    : Besicovitch.SixPointConfiguration.dist_red_blue_eq_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:27.538302+00:00
-- url     : https://prove2.me/theorems/8d409fff-5741-5cda-8157-51be56bc2ec5
-- title:
--   Six Point Configuration: dist red blue eq norm
-- statement:
--   A red-blue child distance is the norm of `e - p - w`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L96-L107
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L96-L107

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

theorem Besicovitch.SixPointConfiguration.dist_red_blue_eq_norm (configuration : SixPointConfiguration E)
    (redLabel blueLabel : SixPointLabel) :
    dist (configuration .red redLabel) (configuration .blue blueLabel) =
      ‖configuration.rootDisplacement - configuration.redDisplacement redLabel -
        configuration.bluePullback blueLabel‖ := by sorry
