-- Prove2me | Theorems.hex_58.hex_8d.Thm_GlobalTheory_T_pow_prime_mem_unitFiltrationUnits_min
-- name    : GlobalTheory.T.pow_prime_mem_unitFiltrationUnits_min
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:30.763483+00:00
-- url     : https://prove2.me/theorems/588df0b9-6668-5f64-9d87-fe10c02ac3be
-- title:
--   T: pow prime mem unit Filtration Units min
-- statement:
--   The T construction uses the pow prime mem unit Filtration Units min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowPrimeMemUnitFiltrationUnitsMinStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowPrimeMemUnitFiltrationUnitsMinStatement.lean#L7-L8

import Mathlib
import Definitions.hex_23.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowPrimeMemUnitFiltrationUnitsMin
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowPrimeMemUnitFiltrationUnitsMinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_prime_mem_unitFiltrationUnits_min : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p e n : ℕ), OrdIs F p e → ∀ x ∈ unitFiltrationUnits F n, x ^ p ∈ unitFiltrationUnits F (min (2 * n) (n + e)) := by sorry
