-- Prove2me | Theorems.hex_95.hex_30.Thm_GlobalTheory_BcUnique_smoothOn_fst
-- name    : GlobalTheory.BcUnique.smoothOn_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:18.933622+00:00
-- url     : https://prove2.me/theorems/9530db69-effe-5684-b8b8-90f5a5cf5beb
-- title:
--   Bc Unique: smooth On fst
-- statement:
--   The Bc Unique construction uses the smooth On fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L48-L52

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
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

theorem GlobalTheory.BcUnique.smoothOn_fst {χ : M → ℂ} (hχ : A.SmoothOn univ χ) : (famAtlas A).SmoothOn univ fun y => χ y.1 := by sorry
