-- Prove2me | Theorems.hex_9b.hex_ba.Thm_GlobalTheory_T_mvPowerSeriesDegreeAdicFiltration_mul_le
-- name    : GlobalTheory.T.mvPowerSeriesDegreeAdicFiltration_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:56:25.311039+00:00
-- url     : https://prove2.me/theorems/9bbab5e5-e1cb-5313-84b2-6a303006c9f6
-- title:
--   T: mv Power Series Degree Adic Filtration mul le
-- statement:
--   The T construction uses the mv Power Series Degree Adic Filtration mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesDegreeAdicFiltrationMulLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesDegreeAdicFiltrationMulLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesDegreeAdicFiltrationMulLe
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesDegreeAdicFiltrationMulLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPowerSeriesDegreeAdicFiltration_mul_le : ∀ (σ R : Type) [CommRing R] (I : Ideal R) (j k : ℕ), filt (σ := σ) I j * filt I k ≤ filt I (j + k) := by sorry
