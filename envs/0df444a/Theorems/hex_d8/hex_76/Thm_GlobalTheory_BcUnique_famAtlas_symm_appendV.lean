-- Prove2me | Theorems.hex_d8.hex_76.Thm_GlobalTheory_BcUnique_famAtlas_symm_appendV
-- name    : GlobalTheory.BcUnique.famAtlas_symm_appendV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:22.224022+00:00
-- url     : https://prove2.me/theorems/d87667a1-32b0-5094-8dcc-231882efed73
-- title:
--   Bc Unique: fam Atlas symm append V
-- statement:
--   The Bc Unique construction uses the fam Atlas symm append V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L37-L39

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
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

theorem GlobalTheory.BcUnique.famAtlas_symm_appendV (v : V n) (s : V 1) : ((famAtlas A).e (j, k)).symm (appendV n 1 (v, s)) =
    ((A.e j).symm v, (sphere.e k).symm s) := by sorry
