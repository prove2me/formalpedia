-- Prove2me | Theorems.hex_69.hex_1d.Thm_GlobalTheory_CompanionTheory_OneSurjC_sprop
-- name    : GlobalTheory.CompanionTheory.OneSurjC.sprop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:34:55.709277+00:00
-- url     : https://prove2.me/theorems/691d8a46-0539-546b-ac86-7ac917dc1df6
-- title:
--   One Surj C: sprop
-- statement:
--   The One Surj C construction uses the sprop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L374-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L374-L404

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneSurjC.sprop {A : Sy.{w} R ι} {B : Sy.{w'} R ι} (m : A.Hom B) (a : ℕ)
    (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h1 : ∀ S hS x, (m.φ S).mapH a (σ S hS x) = x)
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (p : ℕ) (y : (cc B).dcx.X p a) (hy : (cc B).dcx.dv p a y = 0)
    (hb : (cc B).dcx.dh p a y ∈ ((cc B).dcx.col (p + 1)).B a) :
    ∃ x : (cc A).dcx.X p a, (cc A).dcx.dv p a x = 0 ∧ (cc A).dcx.dh p a x ∈ ((cc A).dcx.col (p + 1)).B a ∧
      (hm m).f p a x - y ∈ ((cc B).dcx.col p).B a := by sorry
