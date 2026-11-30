-- Prove2me | Theorems.hex_6d.hex_65.Thm_P2M_PretorsionImageClosed_Statement_geomSum_succ__6058193f0c58
-- name    : P2M_PretorsionImageClosed_Statement_geomSum_succ__6058193f0c58
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:04:03.15938+00:00
-- url     : https://prove2.me/theorems/6d658741-f359-58be-a383-f1c4a3fe62cb
-- title:
--   P2 M Pretorsion Image Closed Statement geom Sum succ  6058193f0c58: P2 M Pretorsion Image Closed Statement geom Sum succ  6058193f0c58
-- statement:
--   The P2 M Pretorsion Image Closed Statement geom Sum succ  6058193f0c58 construction uses the P2 M Pretorsion Image Closed Statement geom Sum succ  6058193f0c58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Gandhi/Delta.lean#L96-L105
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Gandhi/Delta.lean#L96-L105

module
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_87.hex_e0.Def_PretorsionImageClosed_Gandhi_Delta
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open Polynomial

theorem P2M_PretorsionImageClosed_Statement_geomSum_succ__6058193f0c58 (m : ℕ) : geomSum (m + 1) = X * geomSum m + U ^ (m + 1) := by sorry

alias «PretorsionImageClosed».«Statement».«geomSum_succ'» := P2M_PretorsionImageClosed_Statement_geomSum_succ__6058193f0c58
