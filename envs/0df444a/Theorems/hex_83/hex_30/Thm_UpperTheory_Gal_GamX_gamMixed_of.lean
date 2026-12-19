-- Prove2me | Theorems.hex_83.hex_30.Thm_UpperTheory_Gal_GamX_gamMixed_of
-- name    : UpperTheory.Gal.GamX.gamMixed_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:20:07.101661+00:00
-- url     : https://prove2.me/theorems/8330e552-f1f2-5f52-8808-e148ac152bbb
-- title:
--   Gam X: gam Mixed of
-- statement:
--   The Gam X construction uses the gam Mixed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/GamMixedOf.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/GamMixedOf.lean#L59-L73

import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_ValsExtOf
import Definitions.hex_fa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfSplit
import Definitions.hex_5a.hex_57.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_WeakStable
import Definitions.hex_14.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_GamMixedOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open GroundTheory.Global.SemiLocal
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory UpperTheory.Gal UpperTheory.Gal.GamX

theorem UpperTheory.Gal.GamX.gamMixed_of (h1 : GamOne) (h2 : SplitSupp) (h3 : ChsTr) (h4 : RkSupp) (h5 : RkLift) (h6 : UpThru) : GamMixed := by sorry
