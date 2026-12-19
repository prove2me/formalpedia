-- Prove2me | Theorems.hex_70.hex_32.Thm_GlobalTheory_Ord2_noab_inv_det_one
-- name    : GlobalTheory.Ord2.noab_inv_det_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:14:17.405193+00:00
-- url     : https://prove2.me/theorems/7032e6d4-27a8-5bf0-9643-65408a49e5e2
-- title:
--   Ord2: noab inv det one
-- statement:
--   The Ord2 construction uses the noab inv det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L16-L19

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrreduStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisHomZlLipschitzOfKerLeLinearGroupStatement
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRep
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8b.hex_89.Thm_GlobalTheory_SmallMat_Sm_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
open GlobalTheory.SmallMat

theorem GlobalTheory.Ord2.noab_inv_det_one {K : Type} [Field K] (A : GL (Fin 2) K) (h : (A : Matrix (Fin 2) (Fin 2) K).det = 1) :
    ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = (A : Matrix (Fin 2) (Fin 2) K).trace • 1 - A := by sorry
