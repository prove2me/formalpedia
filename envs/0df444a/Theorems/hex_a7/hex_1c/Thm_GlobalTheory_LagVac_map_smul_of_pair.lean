-- Prove2me | Theorems.hex_a7.hex_1c.Thm_GlobalTheory_LagVac_map_smul_of_pair
-- name    : GlobalTheory.LagVac.map_smul_of_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:48:25.012308+00:00
-- url     : https://prove2.me/theorems/a71c2712-bfbb-5aee-94d8-aca6d56a29c4
-- title:
--   Lag Vac: map smul of pair
-- statement:
--   The Lag Vac construction uses the map smul of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L67-L81

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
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
variable {k : Type} [Field k] {κ : Type} [Fintype κ]

theorem GlobalTheory.LagVac.map_smul_of_pair {M : Type} [AddCommGroup M] [Module k M] (wT wM : M →+ (κ → k) × (κ → k)) (p : M → M → k)
    (hp : ∀ (c : k) Y z, p (c • Y) z = c * p Y z)
    (hT : ∀ Y Y', (wT Y).1 ⬝ᵥ (wT Y').2 - (wT Y').1 ⬝ᵥ (wT Y).2 = 0)
    (hTM : ∀ Y z, (wT Y).1 ⬝ᵥ (wM z).2 - (wM z).1 ⬝ᵥ (wT Y).2 = p Y z)
    (hsp : ∀ w, ∃ Y z, wT Y + wM z = w) (c : k) (Y : M) : wT (c • Y) = c • wT Y := by sorry
