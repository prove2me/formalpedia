-- Prove2me | Theorems.hex_49.hex_79.Thm_SNumbers_gainOnSubspace_anti
-- name    : SNumbers.gainOnSubspace_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:11:44.914829+00:00
-- url     : https://prove2.me/theorems/4979c63f-1872-4443-8b79-eac188ad95b1
-- title:
--   SNumbers: gain On Subspace anti
-- statement:
--   Restricting the gain to a subspace `M' ⊆ M` only increases it (smaller
--   inf-domain).
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Bernstein.lean#L191-L197
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Bernstein.lean#L191-L197

module
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
public import Definitions.hex_2f.hex_e2.Def_SNumbers_Injectivity
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem SNumbers.gainOnSubspace_anti {S : X →L[𝕜] Y} {M M' : Submodule 𝕜 X}
    (h_le : M' ≤ M) (hM' : M' ≠ ⊥) :
    gainOnSubspace S M ≤ gainOnSubspace S M' := by sorry
