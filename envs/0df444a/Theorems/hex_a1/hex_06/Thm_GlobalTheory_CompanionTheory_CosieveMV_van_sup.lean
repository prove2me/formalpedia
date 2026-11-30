-- Prove2me | Theorems.hex_a1.hex_06.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_sup
-- name    : GlobalTheory.CompanionTheory.CosieveMV.van_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:05.07668+00:00
-- url     : https://prove2.me/theorems/a1067f5f-9254-565f-9c39-efcf71669fff
-- title:
--   Cosieve MV: van sup
-- statement:
--   The Cosieve MV construction uses the van sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingFromCover.lean#L77-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingFromCover.lean#L77-L120

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F}

theorem GlobalTheory.CompanionTheory.CosieveMV.van_sup {U V : ObjectProperty C} (hU : Cosieve U) (hV : Cosieve V) {j : ℕ}
    (h1 : Van F U j) (h2 : Van F V j) (h3 : ∀ i, j = i + 1 → Van F (fun T => U T ∧ V T) i) :
    Van F (fun T => U T ∨ V T) j := by sorry
