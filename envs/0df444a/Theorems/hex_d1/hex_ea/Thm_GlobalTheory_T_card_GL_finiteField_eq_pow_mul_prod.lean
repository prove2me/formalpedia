-- Prove2me | Theorems.hex_d1.hex_ea.Thm_GlobalTheory_T_card_GL_finiteField_eq_pow_mul_prod
-- name    : GlobalTheory.T.card_GL_finiteField_eq_pow_mul_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:30.351946+00:00
-- url     : https://prove2.me/theorems/d1eadd9d-2589-50f7-87da-45db80acfaf2
-- title:
--   T: card GL finite Field eq pow mul prod
-- statement:
--   The T construction uses the card GL finite Field eq pow mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardGLFiniteFieldEqPowMulProdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardGLFiniteFieldEqPowMulProdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_93.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLFiniteFieldEqPowMulProd
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_7f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLFiniteFieldEqPowMulProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_GL_finiteField_eq_pow_mul_prod : ∀ (k : Type) [Field k] [Fintype k] (r : ℕ), (Nat.card (GL (Fin r) k) : ℝ) = (Fintype.card k : ℝ) ^ (r * r) * Formalism.MainNotions.ZetaProductPairs.qE (Fintype.card k : ℝ) 1 r := by sorry
