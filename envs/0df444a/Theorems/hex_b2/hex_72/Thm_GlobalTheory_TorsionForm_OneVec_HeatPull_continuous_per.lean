-- Prove2me | Theorems.hex_b2.hex_72.Thm_GlobalTheory_TorsionForm_OneVec_HeatPull_continuous_per
-- name    : GlobalTheory.TorsionForm.OneVec.HeatPull.continuous_per
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:09.804147+00:00
-- url     : https://prove2.me/theorems/b272165e-0ac7-53f4-ab45-f58935f74300
-- title:
--   Heat Pull: continuous per
-- statement:
--   The Heat Pull construction uses the continuous per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L51-L54

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSectionsStatement
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
import Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm.OneVec.HeatPull

theorem GlobalTheory.TorsionForm.OneVec.HeatPull.continuous_per {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Continuous (per τ) := by sorry
