-- Prove2me | Theorems.hex_78.hex_3b.Thm_GlobalTheory_CompanionTheory_OneSurjC_surjS
-- name    : GlobalTheory.CompanionTheory.OneSurjC.surjS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:34:57.030999+00:00
-- url     : https://prove2.me/theorems/783b0a79-200b-5998-8a25-417765af3dde
-- title:
--   One Surj C: surj S
-- statement:
--   The One Surj C construction uses the surj S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L406-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L406-L444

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

theorem GlobalTheory.CompanionTheory.OneSurjC.surjS {A : Sy.{w} R ι} {B : Sy.{w'} R ι} (m : A.Hom B) (a : ℕ) (hA : A.Desc) (hB : B.Desc) (oA : A.One a) (oB : B.One a)
    (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h1 : ∀ S hS x, (m.φ S).mapH a (σ S hS x) = x)
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (n : ℕ) : Function.Surjective ((m.φ ∅).mapH n) := by sorry
