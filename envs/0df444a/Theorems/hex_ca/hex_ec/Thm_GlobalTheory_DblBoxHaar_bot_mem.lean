-- Prove2me | Theorems.hex_ca.hex_ec.Thm_GlobalTheory_DblBoxHaar_bot_mem
-- name    : GlobalTheory.DblBoxHaar.bot_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:53:49.129924+00:00
-- url     : https://prove2.me/theorems/caec814f-f86c-5a38-a873-319a9c7e235e
-- title:
--   Dbl Box Haar: bot mem
-- statement:
--   The Dbl Box Haar construction uses the bot mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L96-L98

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceBoxProductInnerFactorizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
noncomputable section
open GlobalTheory GlobalTheory.DblBoxHaar
open MeasureTheory GlobalTheory.DblBox
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.DblBoxHaar.bot_mem {g : WO S (GlobalTheory.Doubling.dblSp T)} (hg : g ∈ ratL (GlobalTheory.Doubling.dblSp T) S) : bot g ∈ ratL T S := by sorry
