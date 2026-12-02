-- Prove2me | Theorems.hex_85.hex_27.Thm_Besicovitch_gramMu_pos
-- name    : Besicovitch.gramMu_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:40.926326+00:00
-- url     : https://prove2.me/theorems/8527973f-7a8a-5ce8-91ef-17225af5fd92
-- title:
--   Besicovitch: gram Mu pos
-- statement:
--   The Besicovitch construction uses the gram Mu pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L44-L44
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L44-L44

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch

theorem Besicovitch.gramMu_pos : 0 < gramMu := by sorry
