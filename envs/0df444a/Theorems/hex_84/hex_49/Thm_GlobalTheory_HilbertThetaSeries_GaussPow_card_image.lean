-- Prove2me | Theorems.hex_84.hex_49.Thm_GlobalTheory_HilbertThetaSeries_GaussPow_card_image
-- name    : GlobalTheory.HilbertThetaSeries.GaussPow.card_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:50:14.859399+00:00
-- url     : https://prove2.me/theorems/84494187-bd68-5d5a-8a19-153aad8bc413
-- title:
--   Gauss Pow: card image
-- statement:
--   The Gauss Pow construction uses the card image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/LatticeNormalizedGaussSumEighthRoot.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/LatticeNormalizedGaussSumEighthRoot.lean#L43-L69

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_46.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_QuadraticGaussSumPowEightEqCardMulRadicalPowFour
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Definitions.hex_e5.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsFiniteRepsScaledLatticeCardNorm
import Definitions.hex_ae.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_LatticeNormalizedGaussSumEighthRoot
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_74.hex_a1.Thm_Formalism_FrobeniusOrbits_ThickExists_card_image
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussPow

theorem GlobalTheory.HilbertThetaSeries.GaussPow.card_image {V : Type} [AddCommGroup V] {A B C : AddSubgroup V} (hCB : C ≤ B)
    (P : B ⧸ A.addSubgroupOf B → Prop) (hAC : A ≤ C)
    (hP : ∀ x : B, P (QuotientAddGroup.mk x) ↔ x.1 ∈ C) :
    Nat.card {u // P u} = A.relIndex C := by sorry
