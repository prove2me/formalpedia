-- Prove2me | Theorems.hex_d8.hex_da.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thetaGL_thetaGL__cef20b3b7291
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thetaGL_thetaGL__cef20b3b7291
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:19:04.550123+00:00
-- url     : https://prove2.me/theorems/d8daf8fd-5e87-5375-b2a7-199fdda2ec29
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 Rig theta GL theta GL  cef20b3b7291: P2 M Positivity Theory Rg Bc Archbc B B M4 Rig theta GL theta GL  cef20b3b7291
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 Rig theta GL theta GL  cef20b3b7291 construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 Rig theta GL theta GL  cef20b3b7291 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/MaximalCurveCore.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/MaximalCurveCore.lean#L63-L75

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_68.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_DiagonalConjDistinctValuationsEq
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemCentIffTwConj
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_9d.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_MaximalCurveCore
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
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
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.CuspRep
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.Rig
variable {R : Type} [CommRing R]

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thetaGL_thetaGL__cef20b3b7291 (n : ℕ) (c : R →+* R) (hc : ∀ x, c (c x) = x) (g : GL (Fin n) R) :
    thetaGL n c (thetaGL n c g) = g := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«Rig».«thetaGL_thetaGL'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thetaGL_thetaGL__cef20b3b7291
