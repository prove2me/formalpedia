-- Prove2me | Theorems.hex_96.hex_ee.Thm_GlobalTheory_BlockWindow_jointTB_of_jumpWindow
-- name    : GlobalTheory.BlockWindow.jointTB_of_jumpWindow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:18.746499+00:00
-- url     : https://prove2.me/theorems/96ee5f0f-326b-5e77-8b3c-6e0c3e1abb1b
-- title:
--   Block Window: joint TB of jump Window
-- statement:
--   The Block Window construction uses the joint TB of jump Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpWindowBlockExponentConditionOfJumpWindow.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpWindowBlockExponentConditionOfJumpWindow.lean#L14-L49

import Mathlib
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_d0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowAndBlockExponentOfEmbeddingsStatement
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_9e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldUnramified
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFinrankKs
import Definitions.hex_c2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.BlockWindow

theorem GlobalTheory.BlockWindow.jointTB_of_jumpWindow : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (h₁ : ℕ), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → D.R.t ≤ h₁ → GlobalTheory.BlockWindow.JumpWindow D i r π h₁ → GlobalTheory.BlockWindow.JointTB D HW F i r π h₁ h₁ (GlobalTheory.HubLoc.cBnum (D.nd.l i) h₁ D.R.t (4 * D.R.n * D.R.nV)) := by sorry
