-- Prove2me | Theorems.hex_6e.hex_b0.Thm_P2M_GlobalTheory_RealGal_SignChar_QCM_ext__05b1e90e0835
-- name    : P2M_GlobalTheory_RealGal_SignChar_QCM_ext__05b1e90e0835
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:02:00.300331+00:00
-- url     : https://prove2.me/theorems/6eb04838-8ba4-5a7e-9488-42aaca5bb2a7
-- title:
--   P2 M Global Theory Real Gal Sign Char QCM ext  05b1e90e0835: P2 M Global Theory Real Gal Sign Char QCM ext  05b1e90e0835
-- statement:
--   The P2 M Global Theory Real Gal Sign Char QCM ext  05b1e90e0835 construction uses the P2 M Global Theory Real Gal Sign Char QCM ext  05b1e90e0835 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/RangeRes.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/RangeRes.lean#L54-L55

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Definitions.hex_d5.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealTransport_RealTransport
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_e1.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_RangeRes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_f8.Thm_P2M_GlobalTheory_IdemSupport_Comp_ext__fca03773c563

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc GlobalTheory.RealGal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RealGal GlobalTheory.RealGal.SignChar
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem P2M_GlobalTheory_RealGal_SignChar_QCM_ext__05b1e90e0835 {Q Q' : QCM F Ω} (h : Q.K = Q'.K) : Q = Q' := by sorry

alias «GlobalTheory».«RealGal».«SignChar».«QCM».«ext'» := P2M_GlobalTheory_RealGal_SignChar_QCM_ext__05b1e90e0835
