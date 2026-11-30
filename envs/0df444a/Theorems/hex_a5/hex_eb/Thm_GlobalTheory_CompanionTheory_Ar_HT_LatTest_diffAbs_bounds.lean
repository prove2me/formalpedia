-- Prove2me | Theorems.hex_a5.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_diffAbs_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.diffAbs_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:32.891693+00:00
-- url     : https://prove2.me/theorems/a5eb3bbe-ff4a-44e8-91d1-c7489ce2cfad
-- title:
--   Lat Test: diff Abs bounds
-- statement:
--   The Lat Test construction uses the diff Abs bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L236-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L236-L252

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.diffAbs_bounds (v : Valuation K NNReal) (σ : E →+* K) :
    0 < diffAbs v σ ∧ diffAbs v σ ≤ 1 ∧
      ∀ x ∈ differentIdeal ℤ (𝓞 E), v (σ (x : E)) ≤ diffAbs v σ := by sorry
