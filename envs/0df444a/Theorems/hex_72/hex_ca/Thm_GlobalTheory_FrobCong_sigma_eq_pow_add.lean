-- Prove2me | Theorems.hex_72.hex_ca.Thm_GlobalTheory_FrobCong_sigma_eq_pow_add
-- name    : GlobalTheory.FrobCong.sigma_eq_pow_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:55.294562+00:00
-- url     : https://prove2.me/theorems/72ca4b29-8187-5b09-b35d-71ad1295a2c3
-- title:
--   Frob Cong: sigma eq pow add
-- statement:
--   The Frob Cong construction uses the sigma eq pow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittTiltFrobeniusEqPowAddMul.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittTiltFrobeniusEqPowAddMul.lean#L7-L13

import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_88.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTiltFrobeniusEqPowAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.FrobCong

theorem GlobalTheory.FrobCong.sigma_eq_pow_add (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (w : Wq l a) :
    ∃ x : Wq l a, sigma l a w = w ^ l + (l : Wq l a) * x := by sorry
