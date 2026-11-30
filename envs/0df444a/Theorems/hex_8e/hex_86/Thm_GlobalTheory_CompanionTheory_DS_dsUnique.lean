-- Prove2me | Theorems.hex_8e.hex_86.Thm_GlobalTheory_CompanionTheory_DS_dsUnique
-- name    : GlobalTheory.CompanionTheory.DS.dsUnique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:49.865685+00:00
-- url     : https://prove2.me/theorems/8e867932-2b26-5e35-bace-2980ac2dac20
-- title:
--   DS: ds Unique
-- statement:
--   The DS construction uses the ds Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ExistsDiagonalCongrOfSimilitudeDistinctEigenvalu.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ExistsDiagonalCongrOfSimilitudeDistinctEigenvalu.lean#L10-L12

import Mathlib
import Definitions.hex_c5.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_JetCones_KTypePosCone
import Definitions.hex_86.hex_f6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_TopUniq
import Definitions.hex_01.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvalu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra Finset GlobalTheory.CompanionTheory.DS
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DS

theorem GlobalTheory.CompanionTheory.DS.dsUnique : GlobalTheory.CompanionTheory.DS.DSUnique := by sorry
