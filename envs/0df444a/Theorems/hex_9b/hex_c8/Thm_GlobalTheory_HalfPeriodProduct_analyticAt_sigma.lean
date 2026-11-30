-- Prove2me | Theorems.hex_9b.hex_c8.Thm_GlobalTheory_HalfPeriodProduct_analyticAt_sigma
-- name    : GlobalTheory.HalfPeriodProduct.analyticAt_sigma
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:35.30232+00:00
-- url     : https://prove2.me/theorems/9bc85115-1bd1-4870-9d7e-e62dbe8d59d2
-- title:
--   Half Period Product: analytic At sigma
-- statement:
--   The Half Period Product construction uses the analytic At sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L36-L37

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F

theorem GlobalTheory.HalfPeriodProduct.analyticAt_sigma (L : PeriodPair) (b z₀ : ℂ) : AnalyticAt ℂ (fun z => wSigma L (z + b)) z₀ := by sorry
