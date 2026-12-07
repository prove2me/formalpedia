-- Prove2me | Theorems.hex_81.hex_5f.Thm_GlobalTheory_BcUnique_sphFin_apply
-- name    : GlobalTheory.BcUnique.sphFin_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:28.836104+00:00
-- url     : https://prove2.me/theorems/815fd355-81e5-529b-81fc-a1062738cac1
-- title:
--   Bc Unique: sph Fin apply
-- statement:
--   The Bc Unique construction uses the sph Fin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppendVMemFamAtlasTarget.lean#L26-L30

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

theorem GlobalTheory.BcUnique.sphFin_apply (w : ℂ) : sphere.e sphFin (w : OnePoint ℂ) = EuclideanSpace.single 0 w := by sorry
