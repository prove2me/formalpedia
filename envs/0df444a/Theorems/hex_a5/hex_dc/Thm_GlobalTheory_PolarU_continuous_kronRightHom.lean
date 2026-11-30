-- Prove2me | Theorems.hex_a5.hex_dc.Thm_GlobalTheory_PolarU_continuous_kronRightHom
-- name    : GlobalTheory.PolarU.continuous_kronRightHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:17:04.181482+00:00
-- url     : https://prove2.me/theorems/a5dc7826-b51e-5328-9b76-f88d68e54320
-- title:
--   Polar U: continuous kron Right Hom
-- statement:
--   The Polar U construction uses the continuous kron Right Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KroneckerTransposeMulVecVecM.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KroneckerTransposeMulVecVecM.lean#L34-L37

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_51.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KroneckerTransposeMulVecVecM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.PolarU.continuous_kronRightHom : Continuous (kronRightHom m n) := by sorry
