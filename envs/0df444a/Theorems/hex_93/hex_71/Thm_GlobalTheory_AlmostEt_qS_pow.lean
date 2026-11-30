-- Prove2me | Theorems.hex_93.hex_71.Thm_GlobalTheory_AlmostEt_qS_pow
-- name    : GlobalTheory.AlmostEt.qS_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:07.461128+00:00
-- url     : https://prove2.me/theorems/93712b9e-4bac-5787-9ee2-6ca375391f61
-- title:
--   Almost Et: q S pow
-- statement:
--   The Almost Et construction uses the q S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerDOfPowEq.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerDOfPowEq.lean#L33-L41

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.qS_pow (T : Tower p Ω) (n k : ℕ) : qS T (n + k) ^ (p ^ k) = qS T n := by sorry
