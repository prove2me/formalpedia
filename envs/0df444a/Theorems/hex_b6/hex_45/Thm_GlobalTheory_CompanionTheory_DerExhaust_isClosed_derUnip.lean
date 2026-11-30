-- Prove2me | Theorems.hex_b6.hex_45.Thm_GlobalTheory_CompanionTheory_DerExhaust_isClosed_derUnip
-- name    : GlobalTheory.CompanionTheory.DerExhaust.isClosed_derUnip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:06.843338+00:00
-- url     : https://prove2.me/theorems/b645cc27-c4a9-5381-99ec-183f361fc6c8
-- title:
--   Der Exhaust: is Closed der Unip
-- statement:
--   The Der Exhaust construction uses the is Closed der Unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L71-L94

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

theorem GlobalTheory.CompanionTheory.DerExhaust.isClosed_derUnip (N n : ℕ) : IsClosed (derUnip k N n : Set (GL (Fin N) k)) := by sorry
