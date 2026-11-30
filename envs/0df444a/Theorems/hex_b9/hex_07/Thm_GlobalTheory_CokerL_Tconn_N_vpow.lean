-- Prove2me | Theorems.hex_b9.hex_07.Thm_GlobalTheory_CokerL_Tconn_N_vpow
-- name    : GlobalTheory.CokerL.Tconn.N_vpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:26:12.920394+00:00
-- url     : https://prove2.me/theorems/b907e5df-eddf-51c7-93c2-a923da7a9a6b
-- title:
--   Tconn: N vpow
-- statement:
--   The Tconn construction uses the N vpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerDerivationPreservesBreuilKisinSumSubmodule.lean#L7-L13

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerDerivationPreservesBreuilKisinSumSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL GlobalTheory.CokerL.Tconn

theorem GlobalTheory.CokerL.Tconn.N_vpow {K : Type} [NormedField K] (e A' : ℕ) :
    N K (((X : K⟦X⟧) ^ e) ^ A') = ((e * A' : ℕ) : K⟦X⟧) * ((X : K⟦X⟧) ^ e) ^ A' := by sorry
