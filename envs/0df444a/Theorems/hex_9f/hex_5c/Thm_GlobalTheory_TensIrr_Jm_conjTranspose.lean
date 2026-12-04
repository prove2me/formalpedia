-- Prove2me | Theorems.hex_9f.hex_5c.Thm_GlobalTheory_TensIrr_Jm_conjTranspose
-- name    : GlobalTheory.TensIrr.Jm_conjTranspose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:31:21.149463+00:00
-- url     : https://prove2.me/theorems/9f5c5478-19c1-56bd-b93a-f3bbd3105c52
-- title:
--   Tens Irr: Jm conj Transpose
-- statement:
--   The Tens Irr construction uses the Jm conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIrreducibleModules.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIrreducibleModules.lean#L194-L195

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose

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
open scoped Matrix

theorem GlobalTheory.TensIrr.Jm_conjTranspose (R S : ℕ) : (Jm R S)ᴴ = Jm R S := by sorry
