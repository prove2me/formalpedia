-- Prove2me | Theorems.hex_99.hex_7e.Thm_GlobalTheory_VacLine_RhoSlice_singleFin_one_mul
-- name    : GlobalTheory.VacLine.RhoSlice.singleFin_one_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:30.218491+00:00
-- url     : https://prove2.me/theorems/997ec9b7-99b4-588a-a9ae-9edcf21e796c
-- title:
--   Rho Slice: single Fin one mul
-- statement:
--   The Rho Slice construction uses the single Fin one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L28-L33

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacLine.RhoSlice.singleFin_one_mul (v : Pl F) (y : Af F) : singleFin v 1 * y = singleFin v (evalV F v y) := by sorry
