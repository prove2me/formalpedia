-- Prove2me | Theorems.hex_67.hex_90.Thm_GlobalTheory_FinClsLoc_glueL_sh_inv_mul
-- name    : GlobalTheory.FinClsLoc.glueL_sh_inv_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:00.456132+00:00
-- url     : https://prove2.me/theorems/6790df0c-b06c-50e3-aec8-44d4406eedcb
-- title:
--   Fin Cls Loc: glue L sh inv mul
-- statement:
--   The Fin Cls Loc construction uses the glue L sh inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalConjTrivializationAtPlaceAwayP.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalConjTrivializationAtPlaceAwayP.lean#L45-L47

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalConjTrivializationAtPlaceAwayP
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
open GlobalTheory GlobalTheory.FinClsLoc
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinClsLoc.glueL_sh_inv_mul (G : HTGroup p) (c : G.Cˣ) : sh G ((c⁻¹ : G.Cˣ) : G.C) * sh G (c : G.C) = 1 := by sorry
