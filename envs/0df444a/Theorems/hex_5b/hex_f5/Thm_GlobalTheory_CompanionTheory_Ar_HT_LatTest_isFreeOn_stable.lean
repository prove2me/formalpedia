-- Prove2me | Theorems.hex_5b.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_isFreeOn_stable
-- name    : GlobalTheory.CompanionTheory.Ar.HT.LatTest.isFreeOn_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:49:59.162218+00:00
-- url     : https://prove2.me/theorems/5bf5ac82-05b0-455e-bc16-caaebaf7a6c4
-- title:
--   Lat Test: is Free On stable
-- statement:
--   The Lat Test construction uses the is Free On stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L316-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/EigProjRegNeZero.lean#L316-L331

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

theorem GlobalTheory.CompanionTheory.Ar.HT.LatTest.isFreeOn_stable {ρ : 𝓞 E →+* Module.End K V} {X : Submodule A V} {N : ℕ} {t : Fin N → V}
    (h : IsFreeOn ρ X t) (a : 𝓞 E) {x : V} (hx : x ∈ X) : ρ a x ∈ X := by sorry
