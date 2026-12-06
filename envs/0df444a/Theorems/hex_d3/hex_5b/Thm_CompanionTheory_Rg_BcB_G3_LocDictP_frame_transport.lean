-- Prove2me | Theorems.hex_d3.hex_5b.Thm_CompanionTheory_Rg_BcB_G3_LocDictP_frame_transport
-- name    : CompanionTheory.Rg.BcB.G3.LocDictP.frame_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:18:09.187932+00:00
-- url     : https://prove2.me/theorems/d35be492-bccf-5603-a00e-16fa1afd4244
-- title:
--   Loc Dict P: frame transport
-- statement:
--   The Loc Dict P construction uses the frame transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PLocDict.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PLocDict.lean#L13-L22

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_37.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PLocDict
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.LocDictP

theorem CompanionTheory.Rg.BcB.G3.LocDictP.frame_transport {k : Type} [Field k] {n : ℕ} {c : k →+* k} {δ : GL (Fin n) k} {s : k} {B B' : Type}
    [CommRing B] [CommRing B'] {d : B} {ρ : B →+* Matrix (Fin n) (Fin n) k} (e : B ≃+* B')
    (h : IsFrame c δ s d ρ) : IsFrame c δ s (e d) (ρ.comp e.symm.toRingHom) := by sorry
