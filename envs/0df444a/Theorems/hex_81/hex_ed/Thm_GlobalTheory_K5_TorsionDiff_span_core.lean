-- Prove2me | Theorems.hex_81.hex_ed.Thm_GlobalTheory_K5_TorsionDiff_span_core
-- name    : GlobalTheory.K5.TorsionDiff.span_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:47.093012+00:00
-- url     : https://prove2.me/theorems/81ed29c3-6195-56d1-a70f-26adf5888b6d
-- title:
--   Torsion Diff: span core
-- statement:
--   The Torsion Diff construction uses the span core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionKaehlerSpanDlogIndep.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionKaehlerSpanDlogIndep.lean#L38-L62

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOfSmulMkEqZero
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDOfPowEq
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TorsionDiff

theorem GlobalTheory.K5.TorsionDiff.span_core {S M : Type*} [CommRing S] [IsDomain S] [AddCommGroup M] [Module S M]
    (P : S) (hP : P ≠ 0) (n k : ℕ) (hn : 1 ≤ n) (η dz dq dzm dqm : M)
    (zi qi zm qm zim qim x y : S) (hz : zm * zim = 1) (hq : qm * qim = 1)
    (hη : P ^ n • η = 0) (hs : P ^ 2 • η = x • dzm + y • dqm)
    (hdz : (P ^ k * zim) • dzm = zi • dz) (hdq : (P ^ k * qim) • dqm = qi • dq)
    (hind : ∀ x y : S, (x * zim) • dzm + (y * qim) • dqm = 0 →
      (∃ t, P ^ 3 * x = P ^ (n + k - 1) * t) ∧ (∃ t, P ^ 3 * y = P ^ (n + k) * t)) :
    ∃ x y : S, P ^ 6 • η = (x * zi) • dz + (y * qi) • dq := by sorry
