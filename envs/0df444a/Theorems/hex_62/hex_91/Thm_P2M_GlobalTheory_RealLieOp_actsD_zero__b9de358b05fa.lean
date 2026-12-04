-- Prove2me | Theorems.hex_62.hex_91.Thm_P2M_GlobalTheory_RealLieOp_actsD_zero__b9de358b05fa
-- name    : P2M_GlobalTheory_RealLieOp_actsD_zero__b9de358b05fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:49:54.861157+00:00
-- url     : https://prove2.me/theorems/62919ace-0865-5362-bafb-33858be1ba3f
-- title:
--   P2 M Global Theory Real Lie Op acts D zero  b9de358b05fa: P2 M Global Theory Real Lie Op acts D zero  b9de358b05fa
-- statement:
--   The P2 M Global Theory Real Lie Op acts D zero  b9de358b05fa construction uses the P2 M Global Theory Real Lie Op acts D zero  b9de358b05fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealLieOperatorThetaQuotientLine.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealLieOperatorThetaQuotientLine.lean#L23-L29

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealLieOperatorThetaQuotientLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RealLieOp
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.RealLift
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_RealLieOp_actsD_zero__b9de358b05fa (L : ℝ → Module.End ℂ ((κ → AF F) → ℂ)) :
    ActsD (evI F) (fun t => ⇑(L t)) ⇑(0 : SInf F κ) ⇑(0 : SInf F κ) := by sorry

alias «GlobalTheory».«RealLieOp».«actsD_zero'» := P2M_GlobalTheory_RealLieOp_actsD_zero__b9de358b05fa
