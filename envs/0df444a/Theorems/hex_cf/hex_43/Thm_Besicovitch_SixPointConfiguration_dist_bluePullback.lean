-- Prove2me | Theorems.hex_cf.hex_43.Thm_Besicovitch_SixPointConfiguration_dist_bluePullback
-- name    : Besicovitch.SixPointConfiguration.dist_bluePullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:27.555969+00:00
-- url     : https://prove2.me/theorems/cf436984-6adb-5bd6-8c2e-e8ce1dd19d63
-- title:
--   Six Point Configuration: dist blue Pullback
-- statement:
--   Pulling back both blue children preserves their distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L68-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointGeometry.lean#L68-L77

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

theorem Besicovitch.SixPointConfiguration.dist_bluePullback (configuration : SixPointConfiguration E)
    (label₁ label₂ : SixPointLabel) :
    dist (configuration.bluePullback label₁) (configuration.bluePullback label₂) =
      dist (configuration .blue label₁) (configuration .blue label₂) := by sorry
