-- Prove2me | Theorems.hex_b5.hex_84.Thm_GlobalTheory_PsCo_PcEF_MatrixRepresentation_range_mat
-- name    : GlobalTheory.PsCo.PcEF.MatrixRepresentation.range_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:28:08.172098+00:00
-- url     : https://prove2.me/theorems/b584c8d6-5ede-5138-927a-e913da9becf2
-- title:
--   Matrix Representation: range mat
-- statement:
--   The Matrix Representation construction uses the range mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRepUpqMatrixFunction.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRepUpqMatrixFunction.lean#L24-L24

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRepUpqMatrixFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.MatrixRepresentation
variable {n : ℕ} (ε : Fin n → Bool) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem GlobalTheory.PsCo.PcEF.MatrixRepresentation.range_mat : Set.range (mat ε) = Formalism.MainNotions.S.UJset ε := by sorry
