-- Prove2me | Theorems.hex_82.hex_6b.Thm_P2M_GlobalTheory_CutNum_star_majAt__f7f8e7dc07c0
-- name    : P2M_GlobalTheory_CutNum_star_majAt__f7f8e7dc07c0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:19.841808+00:00
-- url     : https://prove2.me/theorems/826b9701-7a81-59ef-a6ff-e4154cb5cbbd
-- title:
--   P2 M Global Theory Cut Num star maj At  f7f8e7dc07c0: P2 M Global Theory Cut Num star maj At  f7f8e7dc07c0
-- statement:
--   The P2 M Global Theory Cut Num star maj At  f7f8e7dc07c0 construction uses the P2 M Global Theory Cut Num star maj At  f7f8e7dc07c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajAtAddRight.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajAtAddRight.lean#L51-L53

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

theorem P2M_GlobalTheory_CutNum_star_majAt__f7f8e7dc07c0 (x y : V) : star (majAt b X v x y) = majAt b X v y x := by sorry

alias «GlobalTheory».«CutNum».«star_majAt'» := P2M_GlobalTheory_CutNum_star_majAt__f7f8e7dc07c0
