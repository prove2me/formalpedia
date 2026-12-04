-- Prove2me | Theorems.hex_50.hex_17.Thm_GlobalTheory_CommonQuot_notMem_sup
-- name    : GlobalTheory.CommonQuot.notMem_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:43:43.936676+00:00
-- url     : https://prove2.me/theorems/5017265c-4401-5873-95df-f68ecc08a206
-- title:
--   Common Quot: not Mem sup
-- statement:
--   The Common Quot construction uses the not Mem sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L287-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L287-L304

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}

theorem GlobalTheory.CommonQuot.notMem_sup {X : GKMod p q} {x0 : X.V} {Λ : Ix p q → ℚ} (hx0 : IsHW X.act Λ x0)
    (hone : ∀ w ∈ hwSub X.act Λ, ∃ c : ℂ, w = c • x0) {A B : Submodule ℂ X.V}
    (hA : ∀ Z, ∀ y ∈ A, X.act Z y ∈ A) (hB : ∀ Z, ∀ y ∈ B, X.act Z y ∈ B)
    (hxA : x0 ∉ A) (hxB : x0 ∉ B) : x0 ∉ A ⊔ B := by sorry
