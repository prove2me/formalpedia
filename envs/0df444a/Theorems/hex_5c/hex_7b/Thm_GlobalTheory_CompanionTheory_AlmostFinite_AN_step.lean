-- Prove2me | Theorems.hex_5c.hex_7b.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_step
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.AN.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:42.595792+00:00
-- url     : https://prove2.me/theorems/5c7bf8cc-9617-5a5f-aadf-d2fa34cdc8de
-- title:
--   AN: step
-- statement:
--   The AN construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L26-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L26-L65

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.CompanionTheory.AlmostFinite.AN.step {I : Ideal R} {c : R}
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {A : Submodule R M} {x : M} (hx : ∀ i ∈ I, i • x ∈ A) (hA : AN c A) :
    AN c (A ⊔ Submodule.span R {x}) := by sorry
