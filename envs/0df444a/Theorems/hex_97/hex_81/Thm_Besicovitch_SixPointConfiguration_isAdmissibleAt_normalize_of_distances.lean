-- Prove2me | Theorems.hex_97.hex_81.Thm_Besicovitch_SixPointConfiguration_isAdmissibleAt_normalize_of_distances
-- name    : Besicovitch.SixPointConfiguration.isAdmissibleAt_normalize_of_distances
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:44.298535+00:00
-- url     : https://prove2.me/theorems/9781da76-e202-5954-aa66-098a1fcc6682
-- title:
--   Six Point Configuration: is Admissible At normalize of distances
-- statement:
--   Distance bounds at scale `scale` give an admissible normalized configuration.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L52-L78
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Normalization.lean#L52-L78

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

theorem Besicovitch.SixPointConfiguration.isAdmissibleAt_normalize_of_distances (configuration : SixPointConfiguration E)
    (origin : E) {scale d γ q s : ℝ} (hscale : 0 < scale)
    (hroot : dist (configuration .red .root) (configuration .blue .root) = scale)
    (hchild : ∀ color label, label ≠ .root →
      dist (configuration color .root) (configuration color label) ≤ d)
    (hsibling : ∀ color,
      2 * γ * d < dist (configuration color .left) (configuration color .right))
    (hq : q = d / scale) (hq_le_one : q ≤ 1) (hs_le : s ≤ γ * q) :
    (configuration.normalize origin scale).IsAdmissibleAt s := by sorry
