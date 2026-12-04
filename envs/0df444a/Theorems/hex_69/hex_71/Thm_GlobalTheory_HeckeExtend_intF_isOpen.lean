-- Prove2me | Theorems.hex_69.hex_71.Thm_GlobalTheory_HeckeExtend_intF_isOpen
-- name    : GlobalTheory.HeckeExtend.intF_isOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:41.841882+00:00
-- url     : https://prove2.me/theorems/69715802-ca34-58c3-8765-d1e7146e604a
-- title:
--   Hecke Extend: int F is Open
-- statement:
--   The Hecke Extend construction uses the int F is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIntegralTensorAdeleMultiples.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIntegralTensorAdeleMultiples.lean#L17-L37

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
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
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable {F : Type} [Field F] [NumberField F]
variable (F)

theorem GlobalTheory.HeckeExtend.intF_isOpen (M : ℕ) (hM : 0 < M) : IsOpen (intF F M) := by sorry
