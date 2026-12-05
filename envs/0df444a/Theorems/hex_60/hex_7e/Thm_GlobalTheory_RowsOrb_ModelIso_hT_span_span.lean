-- Prove2me | Theorems.hex_60.hex_7e.Thm_GlobalTheory_RowsOrb_ModelIso_hT_span_span
-- name    : GlobalTheory.RowsOrb.ModelIso.hT_span_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:44:55.092551+00:00
-- url     : https://prove2.me/theorems/607ecf44-338c-5205-bccb-a540456f62e2
-- title:
--   Model Iso: h T span span
-- statement:
--   The Model Iso construction uses the h T span span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalIsometricDefiniteModel.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalIsometricDefiniteModel.lean#L36-L39

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_33.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel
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
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.ModelIso
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem GlobalTheory.RowsOrb.ModelIso.hT_span_span {y y' : (VS D).V} (hy : y ∈ Submodule.span D.host.E (Set.range X.eX))
    (hy' : y' ∈ Submodule.span D.host.E (Set.range X.eX)) : (VS D).hT y y' = 0 := by sorry
