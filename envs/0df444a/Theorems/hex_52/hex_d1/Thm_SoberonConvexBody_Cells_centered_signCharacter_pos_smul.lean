-- Prove2me | Theorems.hex_52.hex_d1.Thm_SoberonConvexBody_Cells_centered_signCharacter_pos_smul
-- name    : SoberonConvexBody.Cells.centered_signCharacter_pos_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:16.469009+00:00
-- url     : https://prove2.me/theorems/52d100ec-4899-53dd-9f60-eed4257b35fd
-- title:
--   Cells: centered sign Character pos smul
-- statement:
--   Positive dilations preserve the signs of centered hyperplanes.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L48-L57
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L48-L57

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells

theorem SoberonConvexBody.Cells.centered_signCharacter_pos_smul (q : Fin 4 -> E4)
    (I : Walsh4.Index) (r : Real) (hr : 0 < r) (x : E4) :
    signCharacter ⟨ q, fun _ => 0 ⟩ I (r • x) =
      signCharacter ⟨ q, fun _ => 0 ⟩ I x := by sorry
