-- Prove2me | Theorems.hex_c5.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_DualFil_eigProj_zero_form
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualFil.eigProj_zero_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:06.502455+00:00
-- url     : https://prove2.me/theorems/c5f74bb2-8e92-543e-a9dc-9ea84db7cd2b
-- title:
--   Dual Fil: eig Proj zero form
-- statement:
--   The Dual Fil construction uses the eig Proj zero form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeLatticeDualEigenDecomposition.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeLatticeDualEigenDecomposition.lean#L46-L54

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_4c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLatticeDualEigenDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualFil
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] {W : Type} [AddCommGroup W]
  [Module C W]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualFil.eigProj_zero_form (bar : 𝓞 E ≃+* 𝓞 E) (σ : E →+* C) (ρ : 𝓞 E →+* Module.End C W)
    (ρH : 𝓞 E →+* Module.End C (W × Module.Dual C W))
    (hact : ∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))) (φ : Module.Dual C W) :
    HT.eigProj ρH σ (0, φ) = (0, φ ∘ₗ HT.eigProj (ρ.comp (bar : 𝓞 E →+* 𝓞 E)) σ) := by sorry
