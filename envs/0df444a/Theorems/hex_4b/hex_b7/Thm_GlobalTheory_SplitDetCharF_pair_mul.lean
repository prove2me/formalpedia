-- Prove2me | Theorems.hex_4b.hex_b7.Thm_GlobalTheory_SplitDetCharF_pair_mul
-- name    : GlobalTheory.SplitDetCharF.pair_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:13:11.401543+00:00
-- url     : https://prove2.me/theorems/4bb77867-0464-5baf-9e0f-4e6812b78a29
-- title:
--   Split Det Char F: pair mul
-- statement:
--   The Split Det Char F construction uses the pair mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfAbstract.lean#L53-L54

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SplitDetCharF.pair_mul (α β : Af F) : pairA F 0 α * pairA F 0 β = pairA F 0 (α * β) := by sorry
