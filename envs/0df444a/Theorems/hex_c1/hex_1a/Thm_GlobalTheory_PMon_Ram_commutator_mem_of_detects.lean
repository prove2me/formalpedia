-- Prove2me | Theorems.hex_c1.hex_1a.Thm_GlobalTheory_PMon_Ram_commutator_mem_of_detects
-- name    : GlobalTheory.PMon.Ram.commutator_mem_of_detects
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:31.595489+00:00
-- url     : https://prove2.me/theorems/c11a9e46-a5ea-552c-bdd5-25aab186069e
-- title:
--   Ram: commutator mem of detects
-- statement:
--   The Ram construction uses the commutator mem of detects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CommutatorMemOfCoboundaryDetectsQuotient.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CommutatorMemOfCoboundaryDetectsQuotient.lean#L8-L36

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegerCoboundaryAdditiveModPrimePow
import Definitions.hex_eb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommutatorMemOfCoboundaryDetectsQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.commutator_mem_of_detects : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E r : ℕ) (A B : Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → Detects p r A B → ∀ σ ∈ A, ∀ τ ∈ A, σ * τ * σ⁻¹ * τ⁻¹ ∈ B := by sorry
