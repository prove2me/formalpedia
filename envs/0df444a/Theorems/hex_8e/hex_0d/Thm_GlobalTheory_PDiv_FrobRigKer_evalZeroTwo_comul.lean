-- Prove2me | Theorems.hex_8e.hex_0d.Thm_GlobalTheory_PDiv_FrobRigKer_evalZeroTwo_comul
-- name    : GlobalTheory.PDiv.FrobRigKer.evalZeroTwo_comul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:20:13.538071+00:00
-- url     : https://prove2.me/theorems/8e0d2c7e-c13f-5365-9a9b-6d81dc3058aa
-- title:
--   Frob Rig Ker: eval Zero Two comul
-- statement:
--   The Frob Rig Ker construction uses the eval Zero Two comul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmega.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmega.lean#L36-L41

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelIdealEqKernelRelativeFrobeniusStatement
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppOneEqZeroOfKernelIdealOfCompEqPrimeSmulStatement
import Definitions.hex_e7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFrobeniusKernelIdealOfZeroDifferentialStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulPStatement
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmega
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDiv.FrobRigKer
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Bialgebra O A] [Bialgebra O B]

theorem GlobalTheory.PDiv.FrobRigKer.evalZeroTwo_comul (b : A) : evalZeroTwo O A (comul b) = counit (R := O) b := by sorry
