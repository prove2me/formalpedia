-- Prove2me | Theorems.hex_cd.hex_4d.Thm_UpperTheory_GalN_V_unitary_twist
-- name    : UpperTheory.GalN.V.unitary_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:23.530329+00:00
-- url     : https://prove2.me/theorems/cd4d0654-db96-5d77-bed4-6b73afe909c5
-- title:
--   V: unitary twist
-- statement:
--   The V construction uses the unitary twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L34-L45

import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_07.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterRealExponentEqZeroIffIsUnitary
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentUnitarisableTwist
import Definitions.hex_f1.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WinSat
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_2b.hex_f4.Thm_GlobalTheory_HCKTypes_Rel_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model UpperTheory.V.Af
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}

theorem UpperTheory.GalN.V.unitary_twist (hn : 1 ≤ n) (π : CuspSub K n) (t : ℝ) (m : Multiset ℂ) (hm : ∀ τ, π.HasInfChar τ m)
    (hc : m.card = n) (ht : m.sum = (n : ℂ) * t) : (CG.mk (π.twist (absPow K (-t)))).IsUnitary := by sorry
