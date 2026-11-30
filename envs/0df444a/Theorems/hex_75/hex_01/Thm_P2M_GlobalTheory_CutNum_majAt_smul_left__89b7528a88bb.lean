-- Prove2me | Theorems.hex_75.hex_01.Thm_P2M_GlobalTheory_CutNum_majAt_smul_left__89b7528a88bb
-- name    : P2M_GlobalTheory_CutNum_majAt_smul_left__89b7528a88bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:25.218124+00:00
-- url     : https://prove2.me/theorems/7501db1f-63dd-5433-95cc-b538094ed6e4
-- title:
--   P2 M Global Theory Cut Num maj At smul left  89b7528a88bb: P2 M Global Theory Cut Num maj At smul left  89b7528a88bb
-- statement:
--   The P2 M Global Theory Cut Num maj At smul left  89b7528a88bb construction uses the P2 M Global Theory Cut Num maj At smul left  89b7528a88bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajAtAddRight.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajAtAddRight.lean#L41-L46

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_1d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajAtAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt
open GlobalTheory GlobalTheory.CutNum
open Module Formalism.HermitianLatticesTheory
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)

theorem P2M_GlobalTheory_CutNum_majAt_smul_left__89b7528a88bb (a : K) (x y : V) :
    majAt b X v (a • x) y = star (v.embedding a) * majAt b X v x y := by sorry

alias «GlobalTheory».«CutNum».«majAt_smul_left'» := P2M_GlobalTheory_CutNum_majAt_smul_left__89b7528a88bb
