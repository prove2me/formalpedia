-- Prove2me | Theorems.hex_6e.hex_5e.Thm_GlobalTheory_RowsOrb_Uniq_fixedFrameOfWord_isotropicSpan_eq
-- name    : GlobalTheory.RowsOrb.Uniq.fixedFrameOfWord_isotropicSpan_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:07.035208+00:00
-- url     : https://prove2.me/theorems/6e5ec9c2-a11e-5d83-92ef-392b487b618f
-- title:
--   Uniq: fixed Frame Of Word isotropic Span eq
-- statement:
--   The Uniq construction uses the fixed Frame Of Word isotropic Span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L220-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L220-L234

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {D : D7}

theorem GlobalTheory.RowsOrb.Uniq.fixedFrameOfWord_isotropicSpan_eq (X : HidaSetting D) (u : D.what₂.Word) :
    (GlobalTheory.TypeAsm.F0 X u).X = Submodule.span D.host.E (Set.range X.eX) := by sorry
