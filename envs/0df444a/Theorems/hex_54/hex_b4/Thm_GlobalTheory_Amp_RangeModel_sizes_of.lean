-- Prove2me | Theorems.hex_54.hex_b4.Thm_GlobalTheory_Amp_RangeModel_sizes_of
-- name    : GlobalTheory.Amp.RangeModel.sizes_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:16:39.784799+00:00
-- url     : https://prove2.me/theorems/54b46274-0031-5731-a334-e8e8626ad46a
-- title:
--   Range Model: sizes of
-- statement:
--   The Range Model construction uses the sizes of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AbsOfRange.lean#L39-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/AbsOfRange.lean#L39-L95

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_15.hex_74.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RangeModel

theorem GlobalTheory.Amp.RangeModel.sizes_of (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ) (hb : D.host.rdE ≤ large₂.sc.b)
    (h : HypZ D large₂ C' Cl Cg cb Cu cT CT C0) : Sizes D large₂ Cl Cg CT := by sorry
