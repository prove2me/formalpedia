-- Prove2me | Theorems.hex_89.hex_09.Thm_GlobalTheory_LagVac_exists_denom
-- name    : GlobalTheory.LagVac.exists_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:57.113738+00:00
-- url     : https://prove2.me/theorems/890985b0-e131-5b67-bb79-699e9cdd59e3
-- title:
--   Lag Vac: exists denom
-- statement:
--   The Lag Vac construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L87-L98

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_32.hex_e5.Thm_GlobalTheory_CompletedLatticeFinite_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LagVac.exists_denom {ι : Type} [Fintype ι] (c : ι → k) : ∃ N : ℕ, 0 < N ∧ ∀ i, (N : k) * c i ∈ 𝒪[k] := by sorry
