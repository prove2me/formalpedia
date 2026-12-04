-- Prove2me | Theorems.hex_4d.hex_8b.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_val
-- name    : GlobalTheory.CompanionTheory.PolySes.sqMap_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:56:04.139439+00:00
-- url     : https://prove2.me/theorems/4d8bac41-ad4d-5c74-be74-f8ed326e7a1c
-- title:
--   Poly Ses: sq Map val
-- statement:
--   The Poly Ses construction uses the sq Map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L98-L102

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}

theorem GlobalTheory.CompanionTheory.PolySes.sqMap_val {T T' : C} (a b : IdF Φ.A) (φ : T ⟶ T') (z : sqM a b T) (y : Φ.A.obj T)
    (h : z.1 = Ideal.Quotient.mk _ y) : (sqMap a b φ z).1 = Ideal.Quotient.mk _ ((Φ.A.map φ).hom y) := by sorry
