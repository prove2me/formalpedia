-- Prove2me | Theorems.hex_6a.hex_1a.Thm_P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__coe_6160dfd058a4
-- name    : P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__coe_6160dfd058a4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:43.155388+00:00
-- url     : https://prove2.me/theorems/6a1a6842-4e33-54fb-8991-6c68bca6fe55
-- title:
--   P2 M Global Theory Type Asm Cov Trans mk UJ  coe 6160dfd058a4: P2 M Global Theory Type Asm Cov Trans mk UJ  coe 6160dfd058a4
-- statement:
--   The P2 M Global Theory Type Asm Cov Trans mk UJ  coe 6160dfd058a4 construction uses the P2 M Global Theory Type Asm Cov Trans mk UJ  coe 6160dfd058a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetUnipotentOnBesselModels.lean#L50-L53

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
variable {n m : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__coe_6160dfd058a4 (γ : Formalism.REAL.UJ ε) :
    mkUJ' ε (((γ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) = γ := by sorry

alias «GlobalTheory».«TypeAsm».«CovTrans».«mkUJ'_coe» := P2M_GlobalTheory_TypeAsm_CovTrans_mkUJ__coe_6160dfd058a4
