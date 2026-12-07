-- Prove2me | Theorems.hex_b4.hex_58.Thm_GlobalTheory_CompanionTheory_BZRes_OpenOrbit_stdSum_inr_ne_inl
-- name    : GlobalTheory.CompanionTheory.BZRes.OpenOrbit.stdSum_inr_ne_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:24.64071+00:00
-- url     : https://prove2.me/theorems/b4586248-d4a3-56f1-9976-d73ea8c65703
-- title:
--   Open Orbit: std Sum inr ne inl
-- statement:
--   The Open Orbit construction uses the std Sum inr ne inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenDoubleCosetCriterion.lean#L41-L43

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.OpenOrbit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZRes.OpenOrbit.stdSum_inr_ne_inl {r t N : ℕ} (h : r + t = N) (j : Fin t) (l : Fin r) :
    stdSum h (Sum.inr j) ≠ stdSum h (Sum.inl l) := by sorry
