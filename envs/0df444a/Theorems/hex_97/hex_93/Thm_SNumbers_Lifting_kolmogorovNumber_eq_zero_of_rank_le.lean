-- Prove2me | Theorems.hex_97.hex_93.Thm_SNumbers_Lifting_kolmogorovNumber_eq_zero_of_rank_le
-- name    : SNumbers.Lifting.kolmogorovNumber_eq_zero_of_rank_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:12:27.661013+00:00
-- url     : https://prove2.me/theorems/97932a3b-b0db-518a-a12e-fbab6e278ba1
-- title:
--   Lifting: kolmogorov Number eq zero of rank le
-- statement:
--   (S4) Vanishing on operators of rank ≤ n.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L457-L461
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L457-L461

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_cd.hex_e9.Def_SNumbers_KolmogorovLifting
public import Theorems.hex_a4.hex_98.Thm_SNumbers_kolmogorovNumber_eq_zero_of_rank_le

set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal NNReal ENNReal
open ContinuousLinearMap
open SNumbers
open SNumbers.Lifting
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [CompleteSpace X]

theorem SNumbers.Lifting.kolmogorovNumber_eq_zero_of_rank_le {S : X →L[𝕜] Y} {n : ℕ}
    (hS : S.rank ≤ (n : Cardinal)) :
    kolmogorovNumber S n = 0 := by sorry
