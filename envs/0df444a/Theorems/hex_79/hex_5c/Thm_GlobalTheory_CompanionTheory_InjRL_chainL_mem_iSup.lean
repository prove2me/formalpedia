-- Prove2me | Theorems.hex_79.hex_5c.Thm_GlobalTheory_CompanionTheory_InjRL_chainL_mem_iSup
-- name    : GlobalTheory.CompanionTheory.InjRL.chainL_mem_iSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:10.106405+00:00
-- url     : https://prove2.me/theorems/795c97ec-7c77-5485-aaa3-635b3017ce49
-- title:
--   Inj RL: chain L mem i Sup
-- statement:
--   The Inj RL construction uses the chain L mem i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L365-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L365-L384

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

theorem GlobalTheory.CompanionTheory.InjRL.chainL_mem_iSup (E1 E2 : Fin n → Fin n → Module.End ℂ V) (c : Fin n)
    (h : ∀ v : V, v ∈ ⨆ μ : ℂ, (kA E1 E2 c c).eigenspace μ) (t : Cq n V) :
    t ∈ ⨆ μ : ℂ, (FtL E1 E2 c).eigenspace μ := by sorry
