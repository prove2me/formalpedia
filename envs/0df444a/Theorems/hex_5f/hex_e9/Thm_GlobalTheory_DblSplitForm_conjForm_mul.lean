-- Prove2me | Theorems.hex_5f.hex_e9.Thm_GlobalTheory_DblSplitForm_conjForm_mul
-- name    : GlobalTheory.DblSplitForm.conjForm_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:32:13.180562+00:00
-- url     : https://prove2.me/theorems/5fe9a641-594c-5f3a-8fc9-85ac7ac6c08a
-- title:
--   Dbl Split Form: conj Form mul
-- statement:
--   The Dbl Split Form construction uses the conj Form mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFormDoubledSpaceSplitPlace.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFormDoubledSpaceSplitPlace.lean#L80-L85

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceConjHeisenbergInvariantFormStatement
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpDoubledGramDoublingThetaTensor
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_30.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaFunOrientedModelCmStatement
import Definitions.hex_bc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFormDoubledSpaceSplitPlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.DblSplitForm

theorem GlobalTheory.DblSplitForm.conjForm_mul {X : Type} (ℓ : (X → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) (b : X → ℂ) :
    conjForm ℓ (fun y => c * conj (b y)) = c * conj (ℓ b) := by sorry
