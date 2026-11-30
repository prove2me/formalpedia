-- Prove2me | Theorems.hex_70.hex_69.Thm_GlobalTheory_CompanionTheory_NatCoh_exact_one
-- name    : GlobalTheory.CompanionTheory.NatCoh.exact_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:12.415163+00:00
-- url     : https://prove2.me/theorems/7069da12-9f5e-5c51-88b3-5980ea092c53
-- title:
--   Nat Coh: exact one
-- statement:
--   The Nat Coh construction uses the exact one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L393-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L393-L422

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)

theorem GlobalTheory.CompanionTheory.NatCoh.exact_one (σ : R) (hS : SurjUpTo σ (gp N 1 - LinearMap.id)) (y : Ch 1 → Vv N)
    (hy : d N 1 (y : Cn N 1) = 0) :
    ∃ x : Ch 0 → Vv N, ∀ t : Ch 1, (d N 0 (x : Cn N 0) t : Vv N) = σ • y t := by sorry
