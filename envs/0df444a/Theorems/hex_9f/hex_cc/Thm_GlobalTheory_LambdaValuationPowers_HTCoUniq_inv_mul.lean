-- Prove2me | Theorems.hex_9f.hex_cc.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_inv_mul
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.inv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:16:47.560946+00:00
-- url     : https://prove2.me/theorems/9fcc79e0-a2ce-5768-bbbb-7821afa9594b
-- title:
--   HTCo Uniq: inv mul
-- statement:
--   The HTCo Uniq construction uses the inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L52-L60

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_cc.hex_77.Thm_WlocSk_Grp_inv_mul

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
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ K]

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.inv_mul (hn : ∀ (g : Γ) (x : K), ‖g • x‖ = ‖x‖) {lam : Γ → K} {π d x : K} (hd : ‖d‖ ≤ 1) {h t : Γ}
    (hfix : h • lam t = lam t) (hadd : lam (h * t) - lam h - lam t ∈ ball π)
    (h1 : d * lam h - (h • x - x) ∈ ball π) (h2 : d * lam t - (t • x - x) ∈ ball π)
    (h3 : d * lam (h * t) - ((h * t) • x - x) ∈ ball π) : lam t * (h • d - d) ∈ ball π := by sorry
