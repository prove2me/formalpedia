-- Prove2me | Theorems.hex_a0.hex_1a.Thm_GlobalTheory_CompanionTheory_FinLevelTw_continuous_atHom
-- name    : GlobalTheory.CompanionTheory.FinLevelTw.continuous_atHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:36:24.858222+00:00
-- url     : https://prove2.me/theorems/a01a1a12-d7e3-57a8-a064-7217149900ca
-- title:
--   Fin Level Tw: continuous at Hom
-- statement:
--   The Fin Level Tw construction uses the continuous at Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLevelFacts.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLevelFacts.lean#L25-L26

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinLevelTw
open PositivityTheory.Rg.BcB.G8
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.FinLevelTw.continuous_atHom (w : Pl E) : Continuous (atHom (E := E) a b w) := by sorry
