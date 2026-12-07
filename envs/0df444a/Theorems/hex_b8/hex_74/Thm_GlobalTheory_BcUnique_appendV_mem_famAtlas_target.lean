-- Prove2me | Theorems.hex_b8.hex_74.Thm_GlobalTheory_BcUnique_appendV_mem_famAtlas_target
-- name    : GlobalTheory.BcUnique.appendV_mem_famAtlas_target
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:19.065482+00:00
-- url     : https://prove2.me/theorems/b8746eaa-d782-5f99-a360-aa097cec2778
-- title:
--   Bc Unique: append V mem fam Atlas target
-- statement:
--   The Bc Unique construction uses the append V mem fam Atlas target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L44-L46

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.BcUnique
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (j : A.ι) (k : sphere.ι)

theorem GlobalTheory.BcUnique.appendV_mem_famAtlas_target (v : V n) (s : V 1) : appendV n 1 (v, s) ∈ ((famAtlas A).e (j, k)).target ↔
    v ∈ (A.e j).target ∧ s ∈ (sphere.e k).target := by sorry
