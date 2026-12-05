-- Prove2me | Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LagVac_schr_ind
-- name    : GlobalTheory.LagVac.schr_ind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:47:27.228959+00:00
-- url     : https://prove2.me/theorems/c2cc43a8-bc52-5d68-9635-b3377d36bf9e
-- title:
--   Lag Vac: schr ind
-- statement:
--   The Lag Vac construction uses the schr ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L147-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVacuumTransverseLagrangianLocalField.lean#L147-L166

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
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LagVac.schr_ind (hψ : ∀ y ∈ 𝒪[k], ψ y = 1) (w : (κ → k) × (κ → k)) (h1 : ∀ i, w.1 i ∈ 𝒪[k])
    (h2 : ∀ i, ⅟(2 : k) * w.2 i ∈ 𝒪[k]) :
    schr ψ w (Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ))) =
      Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ)) := by sorry
