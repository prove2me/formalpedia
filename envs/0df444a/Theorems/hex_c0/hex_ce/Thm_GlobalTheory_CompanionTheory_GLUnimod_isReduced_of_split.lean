-- Prove2me | Theorems.hex_c0.hex_ce.Thm_GlobalTheory_CompanionTheory_GLUnimod_isReduced_of_split
-- name    : GlobalTheory.CompanionTheory.GLUnimod.isReduced_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:20:09.74249+00:00
-- url     : https://prove2.me/theorems/c0ce39d7-1b7e-5c62-aadb-8b3d2f5ce2c4
-- title:
--   GLUnimod: is Reduced of split
-- statement:
--   The GLUnimod construction uses the is Reduced of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L275-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L275-L285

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

theorem GlobalTheory.CompanionTheory.GLUnimod.isReduced_of_split {A R : Type} [CommRing A] [CommRing R] [IsReduced A] (p : A →+* R)
    (hp : Function.Surjective p) (e : A) (h1 : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0) : IsReduced R := by sorry
