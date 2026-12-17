-- Prove2me | Theorems.hex_a0.hex_24.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thL_eq__554420b2a4cb
-- name    : P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thL_eq__554420b2a4cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:09.785165+00:00
-- url     : https://prove2.me/theorems/a02486fe-e886-5de6-861f-7bdd5d20cc04
-- title:
--   P2 M Positivity Theory Rg Bc Archbc B B M4 Rig th L eq  554420b2a4cb: P2 M Positivity Theory Rg Bc Archbc B B M4 Rig th L eq  554420b2a4cb
-- statement:
--   The P2 M Positivity Theory Rg Bc Archbc B B M4 Rig th L eq  554420b2a4cb construction uses the P2 M Positivity Theory Rg Bc Archbc B B M4 Rig th L eq  554420b2a4cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/MaximalCurveCore.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/MaximalCurveCore.lean#L127-L128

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thL_eq__554420b2a4cb (w : Pl E) (hw : ¬ IsSplitAt w) (n : ℕ) : thL n w = thetaGL n (cj w) := by sorry

alias «PositivityTheory».«Rg».«Bc».«ArchbcB».«B».«M4».«Rig».«thL_eq'» := P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Rig_thL_eq__554420b2a4cb
