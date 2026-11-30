-- Prove2me | Theorems.hex_89.hex_c9.Thm_GlobalTheory_CompanionTheory_CechFull_up_down_pullC
-- name    : GlobalTheory.CompanionTheory.CechFull.up_down_pullC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:09.002553+00:00
-- url     : https://prove2.me/theorems/89c92874-cdf5-5bfc-97d0-448cae322d56
-- title:
--   Cech Full: up down pull C
-- statement:
--   The Cech Full construction uses the up down pull C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechCohomologyFullSubcategoryIso.lean#L79-L81

import Mathlib
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_4e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe u v w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechFull
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ ModuleCat.{w} R) (Q : ObjectProperty C) {ι : Type} (W : ι → ObjectProperty C)
variable {Q W}

theorem GlobalTheory.CompanionTheory.CechFull.up_down_pullC (hW : ∀ α, W α ≤ Q) {n : ℕ} (i : Fin (n + 1) → ι) (m : ℕ)
    (f : CH.Cn ((capT W i).ι ⋙ F) m) :
    (upM F hW i).pullC m ((downM F i).pullC m f) = f := by sorry
