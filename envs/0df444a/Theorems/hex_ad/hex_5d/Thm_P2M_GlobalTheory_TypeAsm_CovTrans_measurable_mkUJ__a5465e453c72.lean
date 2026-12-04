-- Prove2me | Theorems.hex_ad.hex_5d.Thm_P2M_GlobalTheory_TypeAsm_CovTrans_measurable_mkUJ__a5465e453c72
-- name    : P2M_GlobalTheory_TypeAsm_CovTrans_measurable_mkUJ__a5465e453c72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:53.683593+00:00
-- url     : https://prove2.me/theorems/ad5d54b0-7da2-5e9f-a52a-2d14fd16dad5
-- title:
--   P2 M Global Theory Type Asm Cov Trans measurable mk UJ  a5465e453c72: P2 M Global Theory Type Asm Cov Trans measurable mk UJ  a5465e453c72
-- statement:
--   The P2 M Global Theory Type Asm Cov Trans measurable mk UJ  a5465e453c72 construction uses the P2 M Global Theory Type Asm Cov Trans measurable mk UJ  a5465e453c72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L152-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L152-L171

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

theorem P2M_GlobalTheory_TypeAsm_CovTrans_measurable_mkUJ__a5465e453c72 {n m : ℕ} (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin m) ℂ) (Qi : Matrix (Fin m) (Fin n) ℂ) :
    Measurable (fun y : (Fin m → Fin m → ℂ) => mkUJ' ε (Q * Matrix.of y * Qi)) := by sorry

alias «GlobalTheory».«TypeAsm».«CovTrans».«measurable_mkUJ'» := P2M_GlobalTheory_TypeAsm_CovTrans_measurable_mkUJ__a5465e453c72
