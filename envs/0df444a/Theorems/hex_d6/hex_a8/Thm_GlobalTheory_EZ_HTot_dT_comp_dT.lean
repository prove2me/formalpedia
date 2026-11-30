-- Prove2me | Theorems.hex_d6.hex_a8.Thm_GlobalTheory_EZ_HTot_dT_comp_dT
-- name    : GlobalTheory.EZ.HTot.dT_comp_dT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:25.715408+00:00
-- url     : https://prove2.me/theorems/d6a8ccb9-0aab-58e4-9382-2d934efb0395
-- title:
--   HTot: d T comp d T
-- statement:
--   The HTot construction uses the d T comp d T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalNumberZeroOfHorizontal.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalNumberZeroOfHorizontal.lean#L60-L62

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommDStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDTStatement
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegreeStatement
import Definitions.hex_9c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalNumberZeroOfHorizontal
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_EZ_TotSq_dT_comp_dT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ Finset
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.HTot

theorem GlobalTheory.EZ.HTot.dT_comp_dT (a b c d : ℕ) (h : c + d + 2 = a + b) :
    ∑ x ∈ antidiagonal (c + d + 1), dT a b x.1 x.2 ≫ dT x.1 x.2 c d = 0 := by sorry
