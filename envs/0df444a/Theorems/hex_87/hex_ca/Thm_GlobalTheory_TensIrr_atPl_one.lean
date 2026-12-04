-- Prove2me | Theorems.hex_87.hex_ca.Thm_GlobalTheory_TensIrr_atPl_one
-- name    : GlobalTheory.TensIrr.atPl_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:31:18.809405+00:00
-- url     : https://prove2.me/theorems/87cacb35-9749-5836-90e6-9e74d14732a9
-- title:
--   Tens Irr: at Pl one
-- statement:
--   The Tens Irr construction uses the at Pl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIrreducibleModules.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIrreducibleModules.lean#L32-L36

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TensIrr
open Formalism.BasicNotions.TH GlobalTheory.RealLift
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem GlobalTheory.TensIrr.atPl_one (w : ι) : atPl (V := V) w 1 = 1 := by sorry
