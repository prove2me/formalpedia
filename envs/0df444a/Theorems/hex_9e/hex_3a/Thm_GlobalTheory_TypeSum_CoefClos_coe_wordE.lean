-- Prove2me | Theorems.hex_9e.hex_3a.Thm_GlobalTheory_TypeSum_CoefClos_coe_wordE
-- name    : GlobalTheory.TypeSum.CoefClos.coe_wordE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:52.146481+00:00
-- url     : https://prove2.me/theorems/9e3a4b2d-e2a4-5e96-883a-94262eec6609
-- title:
--   Coef Clos: coe word E
-- statement:
--   The Coef Clos construction uses the coe word E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotMemOfMulExp.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotMemOfMulExp.lean#L191-L196

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CoefClos
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CoefClos.coe_wordE (u : List (Ltr ε)) (f : Smo ε) : ((wordE ltrM u f : Smo ε) : Mx n → ℂ) = wordF u f := by sorry
