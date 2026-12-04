-- Prove2me | Theorems.hex_9f.hex_1e.Thm_GlobalTheory_KapLat_ExModel_stdH_smul_left
-- name    : GlobalTheory.KapLat.ExModel.stdH_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:53.575485+00:00
-- url     : https://prove2.me/theorems/9f1ee8a6-e6bb-59c8-b8ec-ca8b7e9c51b4
-- title:
--   Ex Model: std H smul left
-- statement:
--   The Ex Model construction uses the std H smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianMultiplicationModelNonsplit.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianMultiplicationModelNonsplit.lean#L27-L29

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_e7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReducedFreeAlgebraTraceFormPerfect
import Definitions.hex_a5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMultiplicationModelNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
open GlobalTheory GlobalTheory.KapLat GlobalTheory.KapLat.ExModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : Pl E) {n : ℕ}

theorem GlobalTheory.KapLat.ExModel.stdH_smul_left (r : w.adicCompletion E) (a b : Fin n → w.adicCompletion E) :
    stdH w (r • a) b = r * stdH w a b := by sorry
