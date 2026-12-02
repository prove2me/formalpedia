-- Prove2me | Theorems.hex_c3.hex_bb.Thm_Besicovitch_SixPointConfiguration_dist_eq_scale_mul_dist_normalize
-- name    : Besicovitch.SixPointConfiguration.dist_eq_scale_mul_dist_normalize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:46.187166+00:00
-- url     : https://prove2.me/theorems/c3bbca9c-1abd-591f-b061-08b1df5a62b6
-- title:
--   Six Point Configuration: dist eq scale mul dist normalize
-- statement:
--   Multiplying normalized distances by the positive scale recovers physical distances.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L42-L49
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L42-L49

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Besicovitch.SixPointConfiguration

theorem Besicovitch.SixPointConfiguration.dist_eq_scale_mul_dist_normalize (configuration : SixPointConfiguration E)
    (origin : E) {scale : ℝ} (hscale : 0 < scale)
    (color₁ color₂ : SixPointColor) (label₁ label₂ : SixPointLabel) :
    dist (configuration color₁ label₁) (configuration color₂ label₂) =
      scale * dist (configuration.normalize origin scale color₁ label₁)
        (configuration.normalize origin scale color₂ label₂) := by sorry
