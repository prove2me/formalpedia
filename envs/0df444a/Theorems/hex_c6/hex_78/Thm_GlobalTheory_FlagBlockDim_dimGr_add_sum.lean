-- Prove2me | Theorems.hex_c6.hex_78.Thm_GlobalTheory_FlagBlockDim_dimGr_add_sum
-- name    : GlobalTheory.FlagBlockDim.dimGr_add_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:25:00.260528+00:00
-- url     : https://prove2.me/theorems/c678b18a-65d1-5335-92bf-52482ada595f
-- title:
--   Flag Block Dim: dim Gr add sum
-- statement:
--   The Flag Block Dim construction uses the dim Gr add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L19-L29

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CovTest GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagBlockDim

theorem GlobalTheory.FlagBlockDim.dimGr_add_sum (ι : Type) [Fintype ι] (N j : ℕ) (hj : j ≤ N) :
    dimGr ι N j + ∑ a : ι × Bool, rkB ι N j a * (rkB ι N j a - 1) / 2 = Formalism.DegreeFormula.dimFl ι N := by sorry
