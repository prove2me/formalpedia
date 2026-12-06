-- Prove2me | Theorems.hex_b3.hex_a4.Thm_GlobalTheory_CompanionTheory_BcAcris_tens_change
-- name    : GlobalTheory.CompanionTheory.BcAcris.tens_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:19:52.143758+00:00
-- url     : https://prove2.me/theorems/b3a483dd-b445-5ade-9fca-e8cb4ee164ea
-- title:
--   Bc Acris: tens change
-- statement:
--   The Bc Acris construction uses the tens change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrisZeroSurjective.lean#L92-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrisZeroSurjective.lean#L92-L176

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
universe w w'

theorem GlobalTheory.CompanionTheory.BcAcris.tens_change {W A R R' : Type} [CommRing W] [CommRing A] [CommRing R] [CommRing R'] [Algebra W A] [Algebra R R']
    (π : W →+* R) (c : A →+* R') (hc : Function.Surjective c)
    (hcomp : ∀ w, c (algebraMap W A w) = algebraMap R R' (π w)) (hπ : Function.Surjective π) (t : W) (ht : π t = 0)
    (hker : ∀ a, c a = 0 → ∃ b, a = algebraMap W A t * b)
    {B : Type w} [AddCommGroup B] [Module W B] {A₀ : Type w'} [AddCommGroup A₀] [Module R A₀]
    {M₀ H : Type w'} [AddCommGroup M₀] [AddCommGroup H]
    (e : B →ₛₗ[π] A₀) (he : Function.Bijective e) (e' : H →+ M₀) (he' : Function.Bijective e')
    (f : Unit → R' → A₀ → M₀) (f' : Unit → A → B → H) (comm : ∀ a y, e' (f' () a y) = f () (c a) (e y))
    (T : Tens R (N := fun _ : Unit => R') (M := fun _ => A₀) (M' := M₀) f) :
    Tens W (N := fun _ : Unit => A) (M := fun _ => B) (M' := H) f' := by sorry
