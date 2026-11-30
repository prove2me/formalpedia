-- Prove2me | Theorems.hex_9c.hex_23.Thm_GlobalTheory_TorCls_AtP_phiP_conj
-- name    : GlobalTheory.TorCls.AtP.phiP_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:34.648707+00:00
-- url     : https://prove2.me/theorems/9c23a391-2e86-57d5-9151-f47336c376a1
-- title:
--   At P: phi P conj
-- statement:
--   The At P construction uses the phi P conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L286-L292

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

theorem GlobalTheory.TorCls.AtP.phiP_conj (G : HTGroup p) (X : (ℚ_[p] ⊗[ℚ] G.C)ˣ) (z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ) :
    phiP G (X * z.1 * X⁻¹, z.2) = conjW G X (phiP G z) := by sorry
