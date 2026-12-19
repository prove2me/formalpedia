-- Prove2me | Theorems.hex_d7.hex_8e.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_smul_algebraMap
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.smul_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:34:37.391167+00:00
-- url     : https://prove2.me/theorems/d78e4b69-013e-5a69-85c6-fce7d1d3926e
-- title:
--   HTCo Uniq: smul algebra Map
-- statement:
--   The HTCo Uniq construction uses the smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L348-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L348-L350

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0b.hex_55.Thm_PI_IsoDetW_Loc_smul_algebraMap
import Theorems.hex_43.hex_25.Thm_Reformulated_AutPerF_Acris_smul_algebraMap
import Theorems.hex_c0.hex_77.Thm_Reformulated_AutPerF_AinfInv_smul_algebraMap
import Theorems.hex_20.hex_2b.Thm_Reformulated_AutPerF_BcrisPlus_smul_algebraMap
import Theorems.hex_d3.hex_fd.Thm_Reformulated_AutPerF_Bcris_smul_algebraMap
import Theorems.hex_de.hex_c4.Thm_Reformulated_AutPerF_BdRPlus_smul_algebraMap
import Theorems.hex_47.hex_b9.Thm_Reformulated_AutPerF_BdR_smul_algebraMap
import Theorems.hex_a1.hex_70.Thm_Reformulated_AutPerF_Bst_smul_algebraMap
import Theorems.hex_34.hex_49.Thm_Reformulated_AutPerF_CK_smul_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
open ReciprocityTheory.Neutral.Cmp
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.smul_algebraMap (σ : GK ℚ j) (a : ℤ_[l]) : σ (algebraMap ℤ_[l] (Qbar l) a) = algebraMap ℤ_[l] (Qbar l) a := by sorry
