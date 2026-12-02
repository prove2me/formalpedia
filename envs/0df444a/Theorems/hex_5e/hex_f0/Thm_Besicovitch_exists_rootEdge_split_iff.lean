-- Prove2me | Theorems.hex_5e.hex_f0.Thm_Besicovitch_exists_rootEdge_split_iff
-- name    : Besicovitch.exists_rootEdge_split_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:42.247812+00:00
-- url     : https://prove2.me/theorems/5ef080f0-5d5e-52b1-b68e-c44db95675df
-- title:
--   Besicovitch: exists root Edge split iff
-- statement:
--   Exact threshold form of the sixteen-term root-edge minimax.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L41-L86
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L41-L86

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.exists_rootEdge_split_iff {R M T : ℝ}
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 ≤ R) :
    (∃ x : ℝ, 0 ≤ x ∧ x ≤ R ∧
      rootEdgeSplitDiameter R M x rootReach childReach ≤ T) ↔
      2 * M ≤ T ∧ ( ∀ label, rootReach label ≤ T) ∧
      (∀ label, childReach label ≤ T) ∧
      ∀ rootLabel childLabel,
        R + rootReach rootLabel + childReach childLabel ≤ 2 * T := by sorry
