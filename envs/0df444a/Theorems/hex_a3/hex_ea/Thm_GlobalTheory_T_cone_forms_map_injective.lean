-- Prove2me | Theorems.hex_a3.hex_ea.Thm_GlobalTheory_T_cone_forms_map_injective
-- name    : GlobalTheory.T.cone_forms_map_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:44.363428+00:00
-- url     : https://prove2.me/theorems/a3eade73-eb54-53b4-a618-ba3c9b1c560e
-- title:
--   T: cone forms map injective
-- statement:
--   The T construction uses the cone forms map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjective
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_58.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_forms_map_injective : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (a : ℕ), Function.Injective (omMap (K := K) (incl (le_top : (cone S : AddSubmonoid (Gam n d)) ≤ ⊤)) a) := by sorry
