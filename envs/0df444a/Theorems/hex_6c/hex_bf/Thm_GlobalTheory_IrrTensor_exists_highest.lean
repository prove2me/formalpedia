-- Prove2me | Theorems.hex_6c.hex_bf.Thm_GlobalTheory_IrrTensor_exists_highest
-- name    : GlobalTheory.IrrTensor.exists_highest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:10:06.684131+00:00
-- url     : https://prove2.me/theorems/6cbf68b2-761f-5e08-a895-4b9976b96e4d
-- title:
--   Irr Tensor: exists highest
-- statement:
--   The Irr Tensor construction uses the exists highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurAndTensorSubmodule.lean#L75-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurAndTensorSubmodule.lean#L75-L127

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.IrrTensor
variable {p q : ℕ}

theorem GlobalTheory.IrrTensor.exists_highest (M : GKMod p q) [Nontrivial M.V] : ∃ μ v, IsHW M.act μ v := by sorry
