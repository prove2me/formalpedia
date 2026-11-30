-- Prove2me | Theorems.hex_9c.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_eigSub_ne_eigQuot
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_ne_eigQuot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:15.616239+00:00
-- url     : https://prove2.me/theorems/9ccb4531-6a32-408e-bdf7-9b4d6c7a8422
-- title:
--   Lat Test: eig Sub ne eig Quot
-- statement:
--   The Lat Test construction uses the eig Sub ne eig Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L333-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L333-L349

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

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigSub_ne_eigQuot [CharZero K] {v : Valuation K NNReal} (hv : v.Integers A)
    {ρ : 𝓞 E →+* Module.End K V} {X : Submodule A V} {t : Fin 1 → V} (h : IsFreeOn ρ X t)
    (σ : E →+* K) (hd : diffAbs v σ < 1) : eigSub ρ σ X ≠ eigQuot ρ σ X := by sorry
