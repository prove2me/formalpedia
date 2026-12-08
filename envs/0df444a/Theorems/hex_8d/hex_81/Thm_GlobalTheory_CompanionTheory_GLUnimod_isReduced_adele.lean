-- Prove2me | Theorems.hex_8d.hex_81.Thm_GlobalTheory_CompanionTheory_GLUnimod_isReduced_adele
-- name    : GlobalTheory.CompanionTheory.GLUnimod.isReduced_adele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:20:09.118515+00:00
-- url     : https://prove2.me/theorems/8d8140f5-b47a-58ae-a2ae-9a5b8e0841ef
-- title:
--   GLUnimod: is Reduced adele
-- statement:
--   The GLUnimod construction uses the is Reduced adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L262-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L262-L273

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

theorem GlobalTheory.CompanionTheory.GLUnimod.isReduced_adele (F : Type) [Field F] [NumberField F] : IsReduced (AF F) := by sorry
