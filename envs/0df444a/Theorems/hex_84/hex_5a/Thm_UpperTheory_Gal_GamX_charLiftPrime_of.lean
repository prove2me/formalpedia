-- Prove2me | Theorems.hex_84.hex_5a.Thm_UpperTheory_Gal_GamX_charLiftPrime_of
-- name    : UpperTheory.Gal.GamX.charLiftPrime_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:51:44.731883+00:00
-- url     : https://prove2.me/theorems/845a7712-8e73-5fc0-8cd0-3b9b8b992a4f
-- title:
--   Gam X: char Lift Prime of
-- statement:
--   The Gam X construction uses the char Lift Prime of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/CharLiftPrimeOf.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/CharLiftPrimeOf.lean#L116-L123

import Definitions.hex_14.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_GamMixedOf
import Definitions.hex_51.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlainTorExistsChars
import Definitions.hex_c8.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_CharLiftPrimeOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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

theorem UpperTheory.Gal.GamX.charLiftPrime_of (h : CharSupp) : CharLiftPrime := by sorry
