-- Prove2me | Theorems.hex_82.hex_7e.Thm_GlobalTheory_PBFc_AWCross_backc_eq
-- name    : GlobalTheory.PBFc.AWCross.backc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:09:39.82415+00:00
-- url     : https://prove2.me/theorems/827e04b3-6a60-4af2-975d-76b013c82fb1
-- title:
--   AWCross: backc eq
-- statement:
--   The AWCross construction uses the backc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L18-L23

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_5d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GagaLineGeneratorEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc GlobalTheory.PBFc.AWCross

theorem GlobalTheory.PBFc.AWCross.backc_eq (M a b : ℕ) (h : a + b ≤ M) : backc M a b = SimplexCategory.subinterval a b h := by sorry
