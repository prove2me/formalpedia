-- Prove2me | Theorems.hex_8b.hex_61.Thm_GlobalTheory_PurityComplete_faithfullyFlat_adicCompletion
-- name    : GlobalTheory.PurityComplete.faithfullyFlat_adicCompletion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:16.548656+00:00
-- url     : https://prove2.me/theorems/8b611ab4-7441-53b8-939d-b5f32157ab08
-- title:
--   Purity Complete: faithfully Flat adic Completion
-- statement:
--   The Purity Complete construction uses the faithfully Flat adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PurityFreeOfCompleteRegularLocal.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PurityFreeOfCompleteRegularLocal.lean#L18-L21

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_56.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRegularLocalRingAdicCompletion
import Definitions.hex_c1.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GDimcpl
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.PurityComplete
variable (R : Type) [CommRing R] [IsRegularLocalRing R]

theorem GlobalTheory.PurityComplete.faithfullyFlat_adicCompletion :
    Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) := by sorry
