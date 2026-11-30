-- Prove2me | Theorems.hex_c2.hex_48.Thm_SNumbers_Lifting_kolmogorovNumber_add_le
-- name    : SNumbers.Lifting.kolmogorovNumber_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:12:13.269488+00:00
-- url     : https://prove2.me/theorems/c2483187-2571-468a-9672-2bc4a4e0bcaf
-- title:
--   Lifting: kolmogorov Number add le
-- statement:
--   The Lifting construction uses the kolmogorov Number add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L291-L298
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L291-L298

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_cd.hex_e9.Def_SNumbers_KolmogorovLifting
public import Theorems.hex_df.hex_04.Thm_SNumbers_kolmogorovNumber_add_le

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

theorem SNumbers.Lifting.kolmogorovNumber_add_le (S T : X →L[𝕜] Y) (n : ℕ) :
    kolmogorovNumber (S + T) n ≤ kolmogorovNumber S n + ‖T‖ := by sorry
