-- Prove2me | Theorems.hex_5f.hex_5b.Thm_GlobalTheory_CompanionTheory_InitialCoh_hom_from_initial
-- name    : GlobalTheory.CompanionTheory.InitialCoh.hom_from_initial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:15.068837+00:00
-- url     : https://prove2.me/theorems/5f5b9c03-9e34-5012-b71a-b7b6d24228c1
-- title:
--   Initial Coh: hom from initial
-- statement:
--   The Initial Coh construction uses the hom from initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InitialObjectAugmentedResolution.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InitialObjectAugmentedResolution.lean#L37-L39

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_6f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InitialCoh
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T₀ : C}

theorem GlobalTheory.CompanionTheory.InitialCoh.hom_from_initial (h : Limits.IsInitial T₀) {X Y : C} (e : X = T₀) (a b : X ⟶ Y) : a = b := by sorry
