-- Prove2me | Theorems.hex_59.hex_d4.Thm_GlobalTheory_BcUnique_mem_famAtlas_target
-- name    : GlobalTheory.BcUnique.mem_famAtlas_target
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:19.531299+00:00
-- url     : https://prove2.me/theorems/59d4a54e-3d09-5ca0-81d0-c7c450c52524
-- title:
--   Bc Unique: mem fam Atlas target
-- statement:
--   The Bc Unique construction uses the mem fam Atlas target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L41-L42

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.BcUnique.mem_famAtlas_target (x : V (n + 1)) : x ∈ ((famAtlas A).e (j, k)).target ↔
    ((appendV n 1).symm x).1 ∈ (A.e j).target ∧ ((appendV n 1).symm x).2 ∈ (sphere.e k).target := by sorry
