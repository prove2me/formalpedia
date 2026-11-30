-- Prove2me | Theorems.hex_8e.hex_39.Thm_GlobalTheory_EX_Scales_exists_mem
-- name    : GlobalTheory.EX.Scales.exists_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:15.428658+00:00
-- url     : https://prove2.me/theorems/8e3967ef-f7cb-59cd-bbed-205dcbad7ae1
-- title:
--   Scales: exists mem
-- statement:
--   The Scales construction uses the exists mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L34-L38

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}

theorem GlobalTheory.EX.Scales.exists_mem (S : Scales la) (hla : 1 ≤ la) {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 52) (y : ℝ) :
    ∃ s : Scale, s.eps = eps ∧ y ≤ s.x ∧ S.Mem s := by sorry
