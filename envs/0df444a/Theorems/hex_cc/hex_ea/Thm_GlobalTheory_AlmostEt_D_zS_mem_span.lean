-- Prove2me | Theorems.hex_cc.hex_ea.Thm_GlobalTheory_AlmostEt_D_zS_mem_span
-- name    : GlobalTheory.AlmostEt.D_zS_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:24.282388+00:00
-- url     : https://prove2.me/theorems/cceaa63e-9fce-5870-80f7-445f8b255d56
-- title:
--   Almost Et: D z S mem span
-- statement:
--   The Almost Et construction uses the D z S mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PSqSmulKaehlerMemSpan.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PSqSmulKaehlerMemSpan.lean#L36-L44

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_9f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostDualTraceDerivationMemSpanValuesStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PSqSmulKaehlerMemSpan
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

theorem GlobalTheory.AlmostEt.D_zS_mem_span (T : Tower p Ω) {k m : ℕ} (h : k ≤ m) :
    KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (zS T k) ∈
      Submodule.span (integralClosure (O0 p) Ω)
        {KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (zS T m),
          KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) (qS T m)} := by sorry
