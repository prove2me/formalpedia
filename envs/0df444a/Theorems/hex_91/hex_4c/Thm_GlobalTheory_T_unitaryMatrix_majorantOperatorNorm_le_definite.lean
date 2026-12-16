-- Prove2me | Theorems.hex_91.hex_4c.Thm_GlobalTheory_T_unitaryMatrix_majorantOperatorNorm_le_definite
-- name    : GlobalTheory.T.unitaryMatrix_majorantOperatorNorm_le_definite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:45:05.780032+00:00
-- url     : https://prove2.me/theorems/914cdafe-b7f8-55c9-b391-3a1dd6aa48a2
-- title:
--   T: unitary Matrix majorant Operator Norm le definite
-- statement:
--   The T construction uses the unitary Matrix majorant Operator Norm le definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMatrixMajorantOperatorNormLeDefiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMatrixMajorantOperatorNormLeDefiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMatrixMajorantOperatorNormLeDefinite
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMatrixMajorantOperatorNormLeDefiniteStatement
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryMatrix_majorantOperatorNorm_le_definite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), (X.p0 = 0 ∨ X.p0 = r) → ∀ x ∈ X.dom, ∀ β : GL (Fin r) E, (∀ v w, herm X.Gm (Matrix.mulVec (β : Matrix (Fin r) (Fin r) E) v) (Matrix.mulVec (β : Matrix (Fin r) (Fin r) E) w) = herm X.Gm v w) → ∀ τ : X.Ψ, GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.OpNormLe X x τ (β : Matrix (Fin r) (Fin r) E) (Real.exp (1 / (3 * (r : ℝ)))) := by sorry
