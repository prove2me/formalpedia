-- Prove2me | Theorems.hex_9c.hex_0a.Thm_GlobalTheory_Mem_WeilEqRank_equalRankSplittingCharsAdmissible_mul_right
-- name    : GlobalTheory.Mem.WeilEqRank.equalRankSplittingCharsAdmissible_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:03:00.088249+00:00
-- url     : https://prove2.me/theorems/9c0a667f-64c4-5abf-aaa3-7dcf31611000
-- title:
--   Weil Eq Rank: equal Rank Splitting Chars Admissible mul right
-- statement:
--   The Weil Eq Rank construction uses the equal Rank Splitting Chars Admissible mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqualRankSplittingCharsAdmissibleMulRight.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqualRankSplittingCharsAdmissibleMulRight.lean#L16-L19

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqualRankSplittingCharsAdmissibleMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilEqRank
variable {D : D7}

theorem GlobalTheory.Mem.WeilEqRank.equalRankSplittingCharsAdmissible_mul_right {V W : HSp D} {χ χ' ν : IdC D} (h : AdmE V W χ χ') (hν : IsHC D ν) (h0 : ResEta D ν 0) :
    AdmE V W χ (χ' * ν) := by sorry
