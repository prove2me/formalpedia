-- Prove2me | Theorems.hex_7e.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_DualRank_comp_eigProj_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualRank.comp_eigProj_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:17.177879+00:00
-- url     : https://prove2.me/theorems/7e57f8c5-f2bd-5cf1-a7f1-87bcbd20ec72
-- title:
--   Dual Rank: comp eig Proj eq
-- statement:
--   The Dual Rank construction uses the comp eig Proj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualModuleConjugateEigenAction.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualModuleConjugateEigenAction.lean#L11-L36

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_2d.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualModuleConjugateEigenAction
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualRank

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.DualRank.comp_eigProj_eq {E : Type} [Field E] [NumberField E] {C : Type} [Field C]
    [Fintype (E →+* C)] {W : Type} [AddCommGroup W] [Module C W]
    {ρ : 𝓞 E →+* Module.End C W} {s' : E →+* C}
    (hsum : ∀ y, ∑ t, HT.eigProj ρ t y = y) {φ : Module.Dual C W}
    (hφ : ∀ a : 𝓞 E, φ ∘ₗ ρ a = s' (a : E) • φ) :
    φ ∘ₗ HT.eigProj ρ s' = φ := by sorry
