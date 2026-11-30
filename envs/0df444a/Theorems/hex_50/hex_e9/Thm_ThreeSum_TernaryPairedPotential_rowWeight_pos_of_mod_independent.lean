-- Prove2me | Theorems.hex_50.hex_e9.Thm_ThreeSum_TernaryPairedPotential_rowWeight_pos_of_mod_independent
-- name    : ThreeSum.TernaryPairedPotential.rowWeight_pos_of_mod_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:10:52.213759+00:00
-- url     : https://prove2.me/theorems/50e9b04f-31d1-49e4-ae83-920115b9015a
-- title:
--   Ternary Paired Potential: row Weight pos of mod independent
-- statement:
--   The Ternary Paired Potential construction uses the row Weight pos of mod independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryPairedPotential.lean#L92-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryPairedPotential.lean#L92-L96

import Definitions.hex_0f.hex_3b.Def_Submission_ThreeSum_TernaryPairedSupport
import Definitions.hex_1b.hex_f0.Def_Submission_ThreeSum_TernaryOriginalRowMenu
import Definitions.hex_09.hex_df.Def_Submission_ThreeSum_TernaryCoverUniformRank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Data.ZMod.Basic
import Definitions.hex_45.hex_fd.Def_Submission_ThreeSum_TernaryCoverOutputCap
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Definitions.hex_a0.hex_15.Def_Submission_ThreeSum_TernaryPairedPotential
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryPairedPotential
open Finset Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {K : Type*} [Field K] [DecidableEq K]

theorem ThreeSum.TernaryPairedPotential.rowWeight_pos_of_mod_independent {ι : Type*} [Fintype ι] {Λ : ℕ}
    (A : ι → Fin Λ → ℤ) (ρ : ℤ →+* K)
    (hA : LinearIndependent K (fun i j => ρ (A i j))) : 0 < rowWeight A := by sorry
