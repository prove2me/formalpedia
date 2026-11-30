-- Prove2me | Theorems.hex_8d.hex_78.Thm_GlobalTheory_TorCls_AtP_exists_anti
-- name    : GlobalTheory.TorCls.AtP.exists_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:17.419342+00:00
-- url     : https://prove2.me/theorems/8d78aa31-f0d8-5c67-affe-98bf122c4558
-- title:
--   At P: exists anti
-- statement:
--   The At P construction uses the exists anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L83-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L83-L147

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.AtP.exists_anti (G : HTGroup p) : ∃ (δ : G.Kq) (d : ℚ), δ ^ 2 = (d : G.Kq) ∧
    IsCMField.complexConj G.F (δ : G.F) = -(δ : G.F) ∧ δ ≠ 0 := by sorry
