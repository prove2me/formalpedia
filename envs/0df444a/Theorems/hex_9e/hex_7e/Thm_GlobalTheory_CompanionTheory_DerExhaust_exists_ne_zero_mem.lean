-- Prove2me | Theorems.hex_9e.hex_7e.Thm_GlobalTheory_CompanionTheory_DerExhaust_exists_ne_zero_mem
-- name    : GlobalTheory.CompanionTheory.DerExhaust.exists_ne_zero_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:05.672254+00:00
-- url     : https://prove2.me/theorems/9e7e16ba-6214-5b77-a97e-dff4c3e136c0
-- title:
--   Der Exhaust: exists ne zero mem
-- statement:
--   The Der Exhaust construction uses the exists ne zero mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentFiniteSetCompactSubgroup.lean#L22-L33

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

theorem GlobalTheory.CompanionTheory.DerExhaust.exists_ne_zero_mem {U : Set k} (hU : U ∈ 𝓝 (0 : k)) : ∃ z : k, z ≠ 0 ∧ z ∈ U := by sorry
