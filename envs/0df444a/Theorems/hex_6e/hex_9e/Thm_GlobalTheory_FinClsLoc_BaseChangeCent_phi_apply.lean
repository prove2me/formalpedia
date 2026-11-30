-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_FinClsLoc_BaseChangeCent_phi_apply
-- name    : GlobalTheory.FinClsLoc.BaseChangeCent.phi_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:13.115392+00:00
-- url     : https://prove2.me/theorems/6e9e3774-1a3e-531a-a58b-2886969b7da8
-- title:
--   Base Change Cent: phi apply
-- statement:
--   The Base Change Cent construction uses the phi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFixedFieldEmbeddingInjective.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFixedFieldEmbeddingInjective.lean#L27-L29

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFixedFieldEmbeddingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinClsLoc GlobalTheory.FinClsLoc.BaseChangeCent
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinClsLoc.BaseChangeCent.phi_apply (G : HTGroup p) (β Y β' c : G.C) :
    phi G β Y β' c = (c * Y - Y * c, β * sh G c * β' - c) := by sorry
