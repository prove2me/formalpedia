-- Prove2me | Theorems.hex_92.hex_bb.Thm_GlobalTheory_CompanionTheory_InjRL_bdL_sub_ne
-- name    : GlobalTheory.CompanionTheory.InjRL.bdL_sub_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:10.638393+00:00
-- url     : https://prove2.me/theorems/92bb98d1-1d57-5c11-ad3a-a9833016866c
-- title:
--   Inj RL: bd L sub ne
-- statement:
--   The Inj RL construction uses the bd L sub ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L67-L90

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

theorem GlobalTheory.CompanionTheory.InjRL.bdL_sub_ne {S S' : Lt n → Prop} (h0 : ∀ l, S' l → S l) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (x : Cq n V) (A : Finset (Lt n)) (h : bdL S E1 E2 x A ≠ bdL S' E1 E2 x A) :
    (∃ l, S l ∧ ¬S' l ∧ annL l x A ≠ 0) ∨
      ∃ l m k, TriL S l m k ∧ ¬(S' l ∧ S' m) ∧ creL k (annL m (annL l x)) A ≠ 0 := by sorry
