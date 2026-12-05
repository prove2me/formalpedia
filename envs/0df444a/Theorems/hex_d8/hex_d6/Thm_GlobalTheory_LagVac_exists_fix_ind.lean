-- Prove2me | Theorems.hex_d8.hex_d6.Thm_GlobalTheory_LagVac_exists_fix_ind
-- name    : GlobalTheory.LagVac.exists_fix_ind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:12.326805+00:00
-- url     : https://prove2.me/theorems/d8d695c7-f613-53a7-ae90-fa277a5941fd
-- title:
--   Lag Vac: exists fix ind
-- statement:
--   The Lag Vac construction uses the exists fix ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L168-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L168-L183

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {κ : Type} [Fintype κ]
variable [Invertible (2 : k)] (ψ : AddChar k ℂ)

theorem GlobalTheory.LagVac.exists_fix_ind (hψ : ∀ y ∈ 𝒪[k], ψ y = 1) {Y Y' : Type} [Fintype Y] [Fintype Y']
    (w : Matrix Y Y' k →+ (κ → k) × (κ → k)) (hw : ∀ (c : k) u, w (c • u) = c • w u) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : Matrix Y Y' k, (∀ r q, u r q ∈ 𝒪[k]) →
      schr ψ (w (N • u)) (Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ))) =
        Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ)) := by sorry
