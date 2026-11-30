-- Prove2me | Theorems.hex_9d.hex_3c.Thm_GlobalTheory_NilCovSec_jInv_sub
-- name    : GlobalTheory.NilCovSec.jInv_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:02:26.902402+00:00
-- url     : https://prove2.me/theorems/9d3c01b0-242f-5b9a-8a5a-62491b286aad
-- title:
--   Nil Cov Sec: j Inv sub
-- statement:
--   The Nil Cov Sec construction uses the j Inv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalLieCoordinates.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalLieCoordinates.lean#L18-L19

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_43.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCovSec
open GlobalTheory.NilCov
variable {n : ℕ}
variable (ε : Fin n → Bool)

theorem GlobalTheory.NilCovSec.jInv_sub (X Y : Matrix (Fin n) (Fin n) ℂ) : jInv ε (X - Y) = jInv ε X - jInv ε Y := by sorry
