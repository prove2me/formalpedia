-- Prove2me | Theorems.hex_97.hex_73.Thm_GlobalTheory_CompanionTheory_GLUnimod_hom_eq_one_pi
-- name    : GlobalTheory.CompanionTheory.GLUnimod.hom_eq_one_pi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:17:49.021497+00:00
-- url     : https://prove2.me/theorems/9773eac8-0f0c-5564-aac4-9132d54881d4
-- title:
--   GLUnimod: hom eq one pi
-- statement:
--   The GLUnimod construction uses the hom eq one pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L45-L81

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ι → Type} [∀ i, Field (k i)]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.GLUnimod.hom_eq_one_pi (Δ : GL n (∀ i, k i) →* ℝ≥0) (hc : ∀ g, (∀ h, g * h = h * g) → Δ g = 1)
    (g : GL n (∀ i, k i)) : Δ g = 1 := by sorry
