-- Prove2me | Theorems.hex_9d.hex_8b.Thm_GlobalTheory_CompanionTheory_InjRL_creL_apply
-- name    : GlobalTheory.CompanionTheory.InjRL.creL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:34:26.229683+00:00
-- url     : https://prove2.me/theorems/9d8be150-9ca3-406c-bd52-0a80af19cec6
-- title:
--   Inj RL: cre L apply
-- statement:
--   The Inj RL construction uses the cre L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L26-L27

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.InjRL.creL_apply (l : Lt n) (x : Cq n V) (A : Finset (Lt n)) :
    creL l x A = if l ∈ A then sgL l A • x (A.erase l) else 0 := by sorry
