-- Prove2me | Theorems.hex_99.hex_4f.Thm_GlobalTheory_RealWeil_PosDet_det_left
-- name    : GlobalTheory.RealWeil.PosDet.det_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:54:18.876111+00:00
-- url     : https://prove2.me/theorems/994f361f-130a-49a4-b211-71b89e78b264
-- title:
--   Pos Det: det left
-- statement:
--   The Pos Det construction uses the det left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfAddSelf.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfAddSelf.lean#L11-L18

import Mathlib
import Definitions.hex_2c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFourierGau
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAddSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Matrix GlobalTheory.RealWeil
open scoped RealInnerProductSpace ContDiff Real ComplexOrder
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.PosDet
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.RealWeil.PosDet.det_left {p : Matrix ι ι ℂ} (pp : p * p = p) (g : Matrix ι ι ℂ) :
    (p * g + (1 - p)).det = (p * g * p + (1 - p)).det := by sorry
