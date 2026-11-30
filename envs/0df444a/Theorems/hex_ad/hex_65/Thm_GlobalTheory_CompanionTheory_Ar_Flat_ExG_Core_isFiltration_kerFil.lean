-- Prove2me | Theorems.hex_ad.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExG_Core_isFiltration_kerFil
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.isFiltration_kerFil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:19.81785+00:00
-- url     : https://prove2.me/theorems/ad6576c4-482b-5c03-b988-e262bfac56b3
-- title:
--   Core: is Filtration ker Fil
-- statement:
--   The Core construction uses the is Filtration ker Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationLatticeMatrixReduction.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationLatticeMatrixReduction.lean#L15-L31

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.isFiltration_kerFil (a : S → w.valuationSubring) (N : ℕ)
    (g : S → (Fin N → C) →ₗ[C] W) : IsFiltration a (kerFil a N g) := by sorry
