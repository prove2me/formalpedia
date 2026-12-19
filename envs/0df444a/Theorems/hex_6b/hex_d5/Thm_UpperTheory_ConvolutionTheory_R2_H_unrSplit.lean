-- Prove2me | Theorems.hex_6b.hex_d5.Thm_UpperTheory_ConvolutionTheory_R2_H_unrSplit
-- name    : UpperTheory.ConvolutionTheory.R2.H.unrSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T03:24:09.64301+00:00
-- url     : https://prove2.me/theorems/6bd57467-f399-5652-a601-694fe88caeeb
-- title:
--   H: unr Split
-- statement:
--   The H construction uses the unr Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/UnrSplit.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/UnrSplit.lean#L17-L31

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_d4.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsSide
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_89.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatLocFree
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_8a.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_UnrSplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_de.hex_ab.Thm_GlobalTheory_AbelianLocusNormalisation_exists_comp
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_LFun_InertChart_exists_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_82.hex_d8.Thm_GroundTheory_Automorphic_IsTraceClass_exists_comp
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.H.unrSplit :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), ThetaLiftTrivialOrbitTermsVanish W M π → ∀ Q : CuspSub E 2, Q.V ≤ span W M π →
      ∀ (v : P F) (w : P E), SplitAt v w → ∀ B, π.HasSat v B → (CG.mk Q).HasSat w B := by sorry
