-- Prove2me | Theorems.hex_78.hex_fa.Thm_Besicovitch_SixPointFiniteProperty_forcesOneRectifiability_of_gt
-- name    : Besicovitch.SixPointFiniteProperty.forcesOneRectifiability_of_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:18.882812+00:00
-- url     : https://prove2.me/theorems/78fa7576-6b5f-5296-a123-deab139e5e9a
-- title:
--   Six Point Finite Property: forces One Rectifiability of gt
-- statement:
--   The finite six-point property at a positive subunit parameter forces one-rectifiability
--   at every larger threshold.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Main/Bound.lean#L41-L57
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Main/Bound.lean#L41-L57

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.SixPointFiniteProperty.forcesOneRectifiability_of_gt {s : ℝ}
    (hfinite : SixPointFiniteProperty E s) (hs : 0 < s) (hs_one : s < 1) {gamma : ℝ}
    (hs_gamma : s < gamma) :
    ForcesOneRectifiability E (ENNReal.ofReal gamma) := by sorry
