-- Prove2me | Theorems.hex_af.hex_87.Thm_GlobalTheory_PMon_Ram_baseChange_fixedField
-- name    : GlobalTheory.PMon.Ram.baseChange_fixedField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:29.116586+00:00
-- url     : https://prove2.me/theorems/af8701a5-3a79-555b-a7d2-9cc9b295daad
-- title:
--   Ram: base Change fixed Field
-- statement:
--   The Ram construction uses the base Change fixed Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisGroupFixedFieldBaseChangeLocalField.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisGroupFixedFieldBaseChangeLocalField.lean#L6-L14

import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalField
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

theorem GlobalTheory.PMon.Ram.baseChange_fixedField :
    ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (A : Subgroup (L ≃ₐ[K] L)), ∃ j : (L ≃ₐ[↥(IntermediateField.fixedField A)] L) →* (L ≃ₐ[K] L), Function.Injective j ∧ j.range = A ∧ (∀ σ x, j σ x = σ x) ∧ ∀ i : ℤ, lowerRamificationGroup ↥(IntermediateField.fixedField A) L i = (lowerRamificationGroup K L i).comap j := by sorry
