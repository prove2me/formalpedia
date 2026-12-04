-- Prove2me | Theorems.hex_4a.hex_cc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:44:19.527651+00:00
-- url     : https://prove2.me/theorems/4acc05b1-ade0-50bf-8831-f13c36404d47
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD is Subquotient comp mul Single 5905a5d11ccd: P2 M Global Theory Companion Theory Hypotheses  TD is Subquotient comp mul Single 5905a5d11ccd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD is Subquotient comp mul Single 5905a5d11ccd construction uses the P2 M Global Theory Companion Theory Hypotheses  TD is Subquotient comp mul Single 5905a5d11ccd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L108-L117

import Mathlib
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
open GlobalTheory.DiagCell
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd {α : Type} [Fintype α] [DecidableEq α] {Γ X : α → Type} [∀ a, Group (Γ a)]
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (ρ : ∀ a, Representation ℂ (Γ a) (X a))
    (hi : ∀ a, (ρ a).IsIrreducible) (c : α) :
    IsSubquotient (ρ c) ((piTensor ρ).comp (MonoidHom.mulSingle Γ c) :
      Representation ℂ (Γ c) (PiTensorProduct ℂ fun a => X a)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«isSubquotient_comp_mulSingle» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd
