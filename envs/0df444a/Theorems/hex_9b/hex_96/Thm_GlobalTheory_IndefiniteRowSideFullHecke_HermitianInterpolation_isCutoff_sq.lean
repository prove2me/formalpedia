-- Prove2me | Theorems.hex_9b.hex_96.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HermitianInterpolation_isCutoff_sq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.isCutoff_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:31.812993+00:00
-- url     : https://prove2.me/theorems/9b964fbb-15bb-4116-ad78-943b0bc31322
-- title:
--   Hermitian Interpolation: is Cutoff sq
-- statement:
--   The Hermitian Interpolation construction uses the is Cutoff sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/HermitianInterpolation.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/HermitianInterpolation.lean#L104-L112

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.isCutoff_sq : IsCutoff fun y => Real.smoothTransition (3 - y) ^ 2 := by sorry
