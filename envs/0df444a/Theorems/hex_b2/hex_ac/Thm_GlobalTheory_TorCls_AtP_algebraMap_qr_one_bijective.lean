-- Prove2me | Theorems.hex_b2.hex_ac.Thm_GlobalTheory_TorCls_AtP_algebraMap_qr_one_bijective
-- name    : GlobalTheory.TorCls.AtP.algebraMap_qr_one_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:25:22.981075+00:00
-- url     : https://prove2.me/theorems/b2acbf12-5b65-5636-ae20-cbb114e3c487
-- title:
--   At P: algebra Map qr one bijective
-- statement:
--   The At P construction uses the algebra Map qr one bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L15-L20

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.TorCls.AtP.algebraMap_qr_one_bijective : Function.Bijective (algebraMap ℚ_[p] (Qr p 1)) := by sorry
