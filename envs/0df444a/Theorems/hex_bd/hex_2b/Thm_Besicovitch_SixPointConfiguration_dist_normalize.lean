-- Prove2me | Theorems.hex_bd.hex_2b.Thm_Besicovitch_SixPointConfiguration_dist_normalize
-- name    : Besicovitch.SixPointConfiguration.dist_normalize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:25.023611+00:00
-- url     : https://prove2.me/theorems/bd2b6b11-a32e-5303-9902-bb3f6427dc9f
-- title:
--   Six Point Configuration: dist normalize
-- statement:
--   Normalization by a positive scale divides every pairwise distance by that scale.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L33-L39
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L33-L39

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

theorem Besicovitch.SixPointConfiguration.dist_normalize (configuration : SixPointConfiguration E)
    (origin : E) {scale : ℝ}
    (hscale : 0 < scale) (color₁ color₂ : SixPointColor) (label₁ label₂ : SixPointLabel) :
    dist (configuration.normalize origin scale color₁ label₁)
        (configuration.normalize origin scale color₂ label₂) =
      dist (configuration color₁ label₁) (configuration color₂ label₂) / scale := by sorry
