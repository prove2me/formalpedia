-- Prove2me | Theorems.hex_8c.hex_89.Thm_GlobalTheory_Dieu_finrank_level
-- name    : GlobalTheory.Dieu.finrank_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:19:50.802619+00:00
-- url     : https://prove2.me/theorems/8c89556d-0c9d-5ded-a830-5c51375168af
-- title:
--   Dieu: finrank level
-- statement:
--   The Dieu construction uses the finrank level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsogenyHeightEqDualSameDegree.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsogenyHeightEqDualSameDegree.lean#L14-L16

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_72.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsogenyHeightEqDualSameDegree
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem GlobalTheory.Dieu.finrank_level (G : PDivGroup p k) (n : ℕ) : Module.finrank k (G.A n) = p ^ (n * G.height) := by sorry
