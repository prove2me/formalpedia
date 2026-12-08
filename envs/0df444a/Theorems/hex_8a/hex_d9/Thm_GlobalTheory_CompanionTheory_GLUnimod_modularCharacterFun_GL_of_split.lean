-- Prove2me | Theorems.hex_8a.hex_d9.Thm_GlobalTheory_CompanionTheory_GLUnimod_modularCharacterFun_GL_of_split
-- name    : GlobalTheory.CompanionTheory.GLUnimod.modularCharacterFun_GL_of_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:16:48.434749+00:00
-- url     : https://prove2.me/theorems/8ad9c5bb-34cf-5842-8743-d5af41f099d3
-- title:
--   GLUnimod: modular Character Fun GL of split
-- statement:
--   The GLUnimod construction uses the modular Character Fun GL of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L329-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L329-L356

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_45.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterAdelicGLEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open MeasureTheory Filter NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicPointsUnimod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [SecondCountableTopology A] {r : ℕ} [LocallyCompactSpace (GL (Fin r) A)]

theorem GlobalTheory.CompanionTheory.GLUnimod.modularCharacterFun_GL_of_split (C : NonUnitalSubring A) (hCc : IsCompact (C : Set A))
    (hsplit : ∀ x : Bool × Fin r × Fin r → A, ∃ (B : Type) (_ : CommRing B) (π : A →+* B) (e : A),
      IsArtinianRing B ∧ IsReduced B ∧ Function.Surjective π ∧ π e = 1 ∧
      (∀ x, π x = 0 → e * x = 0) ∧ ∀ k, (1 - e) * x k ∈ C) (a : GL (Fin r) A) :
    Measure.modularCharacterFun a = 1 := by sorry
