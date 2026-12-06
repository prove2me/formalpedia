-- Prove2me | Theorems.hex_ba.hex_b3.Thm_GlobalTheory_PMon_RatioTransport_iter_lpow
-- name    : GlobalTheory.PMon.RatioTransport.iter_lpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:45:58.848306+00:00
-- url     : https://prove2.me/theorems/bab3634c-4de7-5d13-bea5-65e5c44eb82d
-- title:
--   Ratio Transport: iter lpow
-- statement:
--   The Ratio Transport construction uses the iter lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatioIntegral.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatioIntegral.lean#L27-L32

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioProportionalTarget
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmSubOneNeZeroPt
import Definitions.hex_23.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioIntegral
import Theorems.hex_a1.hex_41.Thm_GlobalTheory_PMon_Gauss_RatioProp_iter_lpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.RatioTransport
open GlobalTheory.PMon.Gauss
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)

theorem GlobalTheory.PMon.RatioTransport.iter_lpow (m j : ℕ) (x : P.R.B) :
    P.φB^[m] ((l : P.R.B) ^ j * x) = (l : P.R.B) ^ j * P.φB^[m] x := by sorry
