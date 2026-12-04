-- Prove2me | Theorems.hex_8f.hex_9a.Thm_GlobalTheory_CommonQuot_quot_of_ker
-- name    : GlobalTheory.CommonQuot.quot_of_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:42:04.621488+00:00
-- url     : https://prove2.me/theorems/8f9a51a3-9e2b-54ab-be38-3f7883d71bd8
-- title:
--   Common Quot: quot of ker
-- statement:
--   The Common Quot construction uses the quot of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L341-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L341-L351

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem GlobalTheory.CommonQuot.quot_of_ker {X Y : GKMod p q} (U : Submodule ℂ X.V) (hU : ∀ Z, ∀ y ∈ U, X.act Z y ∈ U)
    (f : X.V →ₗ[ℂ] Y.V) (hf : Function.Surjective f) (hfe : ∀ Z x, f (X.act Z x) = Y.act Z (f x))
    (hker : LinearMap.ker f ≤ U) :
    ∃ π : Y.V →ₗ[ℂ] (quotMod X U hU).V, GlobalTheory.RealLift.IsQuot Y (quotMod X U hU) π := by sorry
