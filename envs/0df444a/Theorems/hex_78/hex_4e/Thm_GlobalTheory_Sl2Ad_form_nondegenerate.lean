-- Prove2me | Theorems.hex_78.hex_4e.Thm_GlobalTheory_Sl2Ad_form_nondegenerate
-- name    : GlobalTheory.Sl2Ad.form_nondegenerate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:52:26.268644+00:00
-- url     : https://prove2.me/theorems/784e5f5b-939e-5e44-b243-e1a70e2ed540
-- title:
--   Sl2 Ad: form nondegenerate
-- statement:
--   The Sl2 Ad construction uses the form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAugmentationCombinationEqIdTracelessIrredu.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAugmentationCombinationEqIdTracelessIrredu.lean#L36-L38

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZeroStatement
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZeroStatement
import Definitions.hex_3e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducibleStatement
import Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormNeZeroOfStableLineIrreducibleStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThreeStatement
import Definitions.hex_7c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrredu
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_c6.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_form
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_SymLin_Rep_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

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
open GlobalTheory GlobalTheory.Sl2Ad

theorem GlobalTheory.Sl2Ad.form_nondegenerate {K : Type} [Field K] [CharZero K] : (form (K := K)).Nondegenerate := by sorry
