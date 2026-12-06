-- Prove2me | Theorems.hex_bf.hex_75.Thm_GlobalTheory_ThetaUnfold_continuous_infToMixed
-- name    : GlobalTheory.ThetaUnfold.continuous_infToMixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:55:02.360712+00:00
-- url     : https://prove2.me/theorems/bf75ed3b-beea-5b63-8e5d-0f5e64cd6367
-- title:
--   Theta Unfold: continuous inf To Mixed
-- statement:
--   The Theta Unfold construction uses the continuous inf To Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParsevalFundamentalDomainTheta.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParsevalFundamentalDomainTheta.lean#L21-L28

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParsevalFundamentalDomainTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnfold
open GlobalTheory.WeilM
open scoped Classical

theorem GlobalTheory.ThetaUnfold.continuous_infToMixed (F : Type) [Field F] [NumberField F] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by sorry
