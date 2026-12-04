-- Prove2me | Theorems.hex_63.hex_8a.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_les_one
-- name    : CrystallineSemistableComparison.Onto.AffineRelativeForms.les_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:00:50.311221+00:00
-- url     : https://prove2.me/theorems/638a7554-d310-5850-be72-ea767574eced
-- title:
--   Affine Relative Forms: les one
-- statement:
--   The Affine Relative Forms construction uses the les one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L23-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L23-L53

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.AffineRelativeForms
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.Onto.AffineRelativeForms.les_one {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R))
    (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) (a : ℕ) (hL : ∀ j, j ≠ a → Subsingleton (L.H j))
    (hM : ∀ j, j ≠ a → Subsingleton (M.H j)) (hga : Function.Surjective (g.mapH a)) :
    (∀ j, j ≠ a → Subsingleton (K.H j)) ∧ Function.Injective (f.mapH a) ∧
      ∀ x, x ∈ Set.range (f.mapH a) ↔ g.mapH a x = 0 := by sorry
