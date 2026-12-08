-- Prove2me | Theorems.hex_56.hex_24.Thm_GlobalTheory_CompanionTheory_GLUnimod_modularCharacterFun_GL_adele
-- name    : GlobalTheory.CompanionTheory.GLUnimod.modularCharacterFun_GL_adele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:20:09.028258+00:00
-- url     : https://prove2.me/theorems/562447fa-bc5f-5805-8b63-baadc2e5fb74
-- title:
--   GLUnimod: modular Character Fun GL adele
-- statement:
--   The GLUnimod construction uses the modular Character Fun GL adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L365-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModularCharacterAdelicGLEqOne.lean#L365-L375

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CompanionTheory.GLUnimod.modularCharacterFun_GL_adele : ∀ (D : D7) (r : ℕ) [LocallyCompactSpace (GL (Fin r) (AE D))]
    (a : GL (Fin r) (AE D)), Measure.modularCharacterFun a = 1 := by sorry
