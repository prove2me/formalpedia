-- Prove2me | Theorems.hex_93.hex_00.Thm_GlobalTheory_PolarU_eigenvectorMatrix_add_star
-- name    : GlobalTheory.PolarU.eigenvectorMatrix_add_star
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:46:47.473162+00:00
-- url     : https://prove2.me/theorems/9300f870-6a07-4484-8e9a-eaa15aa08b0b
-- title:
--   Polar U: eigenvector Matrix add star
-- statement:
--   The Polar U construction uses the eigenvector Matrix add star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZero.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetAdSqEigenvectorMatrixUnitPNeZero.lean#L63-L70

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_40.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU

theorem GlobalTheory.PolarU.eigenvectorMatrix_add_star {p q : ℕ} (ab cd : PIx p q) :
    eigP ab.1 cd.1 + star (eigP cd.1 ab.1) = if cd = ab then 2 else 0 := by sorry
