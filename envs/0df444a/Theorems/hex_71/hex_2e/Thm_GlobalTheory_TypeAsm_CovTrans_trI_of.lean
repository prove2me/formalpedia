-- Prove2me | Theorems.hex_71.hex_2e.Thm_GlobalTheory_TypeAsm_CovTrans_trI_of
-- name    : GlobalTheory.TypeAsm.CovTrans.trI_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:56.687174+00:00
-- url     : https://prove2.me/theorems/712ed299-371c-57c4-b858-4a6659a0781c
-- title:
--   Cov Trans: tr I of
-- statement:
--   The Cov Trans construction uses the tr I of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L61-L63

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)

theorem GlobalTheory.TypeAsm.CovTrans.trI_of (x : X.B.I.Ginf) (τ : D.what₂.Tau) :
    Matrix.of (trI C x τ) = C.Qi τ * Formalism.MainNotions.S.uMat (x (vOf X τ)) * C.Q τ := by sorry
