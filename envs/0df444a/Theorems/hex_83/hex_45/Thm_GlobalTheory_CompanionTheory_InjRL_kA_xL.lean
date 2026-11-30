-- Prove2me | Theorems.hex_83.hex_45.Thm_GlobalTheory_CompanionTheory_InjRL_kA_xL
-- name    : GlobalTheory.CompanionTheory.InjRL.kA_xL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:11:56.936735+00:00
-- url     : https://prove2.me/theorems/8345c931-b043-5f56-9201-ce8e52823fd5
-- title:
--   Inj RL: k A x L
-- statement:
--   The Inj RL construction uses the k A x L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L266-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L266-L282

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

theorem GlobalTheory.CompanionTheory.InjRL.kA_xL {E1 E2 : Fin n → Fin n → Module.End ℂ V} (hP : IsPairA E1 E2) (l : Lt n) (c : Fin n) (x : V) :
    kA E1 E2 c c (xL E1 E2 l x) = xL E1 E2 l (kA E1 E2 c c x) + (alL l c : ℂ) • xL E1 E2 l x := by sorry
