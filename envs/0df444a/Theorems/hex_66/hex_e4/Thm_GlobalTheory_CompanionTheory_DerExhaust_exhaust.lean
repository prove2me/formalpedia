-- Prove2me | Theorems.hex_66.hex_e4.Thm_GlobalTheory_CompanionTheory_DerExhaust_exhaust
-- name    : GlobalTheory.CompanionTheory.DerExhaust.exhaust
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:05.8794+00:00
-- url     : https://prove2.me/theorems/66e4a55a-968d-58a5-a3a4-ef60a1e35004
-- title:
--   Der Exhaust: exhaust
-- statement:
--   The Der Exhaust construction uses the exhaust property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L123-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L123-L153

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFiniteSetCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.DerExhaust.exhaust : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N n : ℕ) (s : Finset (GL (Fin N) k)), (↑s : Set (GL (Fin N) k)) ⊆ derUnip k N n →
    ∃ L : Subgroup (GL (Fin N) k), L ≤ derUnip k N n ∧ (↑s : Set (GL (Fin N) k)) ⊆ L ∧
      IsCompact (L : Set (GL (Fin N) k)) := by sorry
