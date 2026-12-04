-- Prove2me | Theorems.hex_64.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_offdiag_eq_zero_0204c8df861a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_offdiag_eq_zero_0204c8df861a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:05:30.075334+00:00
-- url     : https://prove2.me/theorems/64aeba7b-fb59-5ade-8415-65e58141acee
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD offdiag eq zero 0204c8df861a: P2 M Global Theory Companion Theory Hypotheses  TD offdiag eq zero 0204c8df861a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD offdiag eq zero 0204c8df861a construction uses the P2 M Global Theory Companion Theory Hypotheses  TD offdiag eq zero 0204c8df861a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L137-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L137-L175

import Mathlib
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_offdiag_eq_zero_0204c8df861a (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) {d : Fin 2 → ℕ}
    (p : ∀ i, Irr k (d i)) {A : Fin 2 → Multiset (IrrGL k)} (hA : ∀ i, HasSupport (p i).π (A i))
    (hAB : ∀ x ∈ A 0, x ∉ A 1) {b : Fin 2 → Fin 2 → ℕ}
    (f : ∀ i, (Σ j, Fin (b i j)) ≃ Fin (d i)) (g : ∀ j, (Σ i, Fin (b i j)) ≃ Fin (d j))
    {τ : Representation ℂ (Levi k fun i => Fin (d i)) Y} (hτ : τ.IsIrreducible) (hτs : IsSmooth τ)
    (y : ∀ i, IrrRep (GL (Fin (d i)) k))
    (hy : ∀ i, IsSubquotient (y i).ρ (τ.comp (MonoidHom.mulSingle (fun i => GL (Fin (d i)) k) i) :
      Representation ℂ (GL (Fin (d i)) k) Y))
    (hys : ∀ i, HasSupport (y i).ρ (A i))
    (h0 : jhMult τ (cellFunctor f g (piTensor fun i => (p i).π)) ≠ 0) : b 0 1 = 0 ∧ b 1 0 = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«offdiag_eq_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_offdiag_eq_zero_0204c8df861a
