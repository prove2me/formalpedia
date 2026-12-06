-- Prove2me | Theorems.hex_79.hex_56.Thm_GlobalTheory_CompanionTheory_EGlue_OneStepProof_hull_le
-- name    : GlobalTheory.CompanionTheory.EGlue.OneStepProof.hull_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:14:52.311314+00:00
-- url     : https://prove2.me/theorems/795622ab-0aaf-5a2e-ad42-ad669b351329
-- title:
--   One Step Proof: hull le
-- statement:
--   The One Step Proof construction uses the hull le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleGluing.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleGluing.lean#L22-L23

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_1e.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleGluing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.OneStepProof
open GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.EGlue.OneStepProof.hull_le {S : Set (Sm E N)} {U : Submodule ℂ (Sm E N)} (hS : S ⊆ U) (hU : IsStable U) : hull S ≤ U := by sorry
