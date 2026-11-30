-- Prove2me | Theorems.hex_a7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_mem_kerFil
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.mem_kerFil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:47:24.827041+00:00
-- url     : https://prove2.me/theorems/a7b35809-cfa1-55ff-9a97-5ef9145fdcb2
-- title:
--   Ex G: mem ker Fil
-- statement:
--   The Ex G construction uses the mem ker Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigCoordApply.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigCoordApply.lean#L22-L24

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.mem_kerFil {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
    {a : S → w.valuationSubring} {r : ℕ} {g : S → (Fin r → C) →ₗ[C] W} {f : S → Fin r → C} :
    f ∈ kerFil a r g ↔ f ∈ freeLattice a r ∧ ∀ s, g s (f s) = 0 := by sorry
