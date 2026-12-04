-- Prove2me | Theorems.hex_52.hex_3d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_cell_diag_9d10d5721abc
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_cell_diag_9d10d5721abc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:44:13.399231+00:00
-- url     : https://prove2.me/theorems/523d3124-c2dc-57f6-8755-c29844d1e965
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD cell diag 9d10d5721abc: P2 M Global Theory Companion Theory Hypotheses  TD cell diag 9d10d5721abc
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD cell diag 9d10d5721abc construction uses the P2 M Global Theory Companion Theory Hypotheses  TD cell diag 9d10d5721abc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L18-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L18-L106

import Mathlib
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_cell_diag_9d10d5721abc {α : Type} [Fintype α] [LinearOrder α] {m : α → Type} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (b : SizeMatrix m m) (hrz : ∀ i j, j ≠ i → b.1 i j = 0)
    (ρ : Representation ℂ (Levi k m) W) (hsm : IsSmooth ρ) :
    ∃ (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ m i) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ m j),
      Nonempty ((cellFunctor f g ρ).Equiv ρ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«cell_diag» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_cell_diag_9d10d5721abc
