-- Prove2me | Theorems.hex_5c.hex_44.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_Wc
-- name    : GlobalTheory.CompanionTheory.CosieveMV.van_Wc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:09.826843+00:00
-- url     : https://prove2.me/theorems/5c44270c-9cb8-50ef-827e-34f3aadbbe88
-- title:
--   Cosieve MV: van Wc
-- statement:
--   The Cosieve MV construction uses the van Wc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingFromCover.lean#L144-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingFromCover.lean#L144-L171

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

theorem GlobalTheory.CompanionTheory.CosieveMV.van_Wc {ι : Type} [DecidableEq ι] {U : ι → ObjectProperty C} (hU : ∀ α, Cosieve (U α))
    (D : ℕ → ℕ → Prop) (E : ℕ → Prop) (hD : ∀ n j, D (n + 1) j → D n j ∧ E j ∧ ∀ i, j = i + 1 → D n i)
    (hcap : ∀ S : Finset ι, S.Nonempty → ∀ j, E j → Van F (capS U S) j) (A : Finset ι) :
    ∀ (S : Finset ι) (j : ℕ), D A.card j → Van F (Wc U A S) j := by sorry
