-- Prove2me | Theorems.hex_4e.hex_19.Thm_GlobalTheory_QSA_Grp_closure_normOneProducts_subgroup_properties
-- name    : GlobalTheory.QSA.Grp.closure_normOneProducts_subgroup_properties
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:38.121622+00:00
-- url     : https://prove2.me/theorems/4e197f20-906c-503a-a5e2-4f514929c9ef
-- title:
--   Grp: closure norm One Products subgroup properties
-- statement:
--   The Grp construction uses the closure norm One Products subgroup properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L169-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosureNormOneProductsSubgroupProperties.lean#L169-L187

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp

theorem GlobalTheory.QSA.Grp.closure_normOneProducts_subgroup_properties : ∀ (F : Type) [Field F] [NumberField F] (a b : F) (ε : AF F), ε * ε = ε →
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), ∀ y ∈ closure (H0 (a := a) (b := b) ε),
      x * y ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), star x ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ δ δ' : ℍ[F, a, b], δ * δ' = 1 → ∀ x ∈ closure (H0 (a := a) (b := b) ε),
      rat δ * x * rat δ' ∈ closure (H0 (a := a) (b := b) ε)) ∧
    (∀ x ∈ closure (H0 (a := a) (b := b) ε), nrm x = 1) := by sorry
