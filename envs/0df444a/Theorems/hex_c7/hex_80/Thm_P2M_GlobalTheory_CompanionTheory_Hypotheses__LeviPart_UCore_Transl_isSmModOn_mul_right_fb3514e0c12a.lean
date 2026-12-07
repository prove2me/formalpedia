-- Prove2me | Theorems.hex_c7.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_isSmModOn_mul_right_fb3514e0c12a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_isSmModOn_mul_right_fb3514e0c12a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:03:00.694519+00:00
-- url     : https://prove2.me/theorems/c780ca55-dc64-51e0-99f6-50f82c78281c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl is Sm Mod On mul right fb3514e0c12a: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl is Sm Mod On mul righ
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl is Sm Mod On mul right fb3514e0c12a construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl is Sm Mod On mul right fb3514e0c12a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L35-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L35-L76

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_b8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FrameFamilyRightTranslate
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Transl
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_isSmModOn_mul_right_fb3514e0c12a (V : HSp D) {Γ : Set (GA D V)} {φ : GA D V → ℂ}
    (h : IsSmModOn D.sp.cm.sig V.gram Γ φ) (b : GA D V) :
    IsSmModOn D.sp.cm.sig V.gram Γ (fun x => φ (x * b)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Transl».«isSmModOn_mul_right» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_isSmModOn_mul_right_fb3514e0c12a
