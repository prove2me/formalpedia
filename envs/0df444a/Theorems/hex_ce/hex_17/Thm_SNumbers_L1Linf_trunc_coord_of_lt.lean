-- Prove2me | Theorems.hex_ce.hex_17.Thm_SNumbers_L1Linf_trunc_coord_of_lt
-- name    : SNumbers.L1Linf.trunc_coord_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T04:53:40.881867+00:00
-- url     : https://prove2.me/theorems/ce171380-f766-558b-97cd-6dca97c985b4
-- title:
--   L1 Linf: trunc coord of lt
-- statement:
--   Below the truncation index the coordinates of `Aₘ` agree with those of `A`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/IdentityL1Linfty.lean#L554-L558
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/IdentityL1Linfty.lean#L554-L558

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Definitions.hex_5e.hex_1b.Def_BasicResults_LittleGrothendieck
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Definitions.hex_7a.hex_16.Def_SNumbers_Examples_IdentityL1Linfty
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]
variable (A : L2 𝕜 →L[𝕜] L1 𝕜) (B : Linf 𝕜 →L[𝕜] L2 𝕜)

theorem SNumbers.L1Linf.trunc_coord_of_lt (m : ℕ) (x : L2 𝕜) {j : ℕ} (hj : j < m) :
    (trunc A m x) j = A x j := by sorry
