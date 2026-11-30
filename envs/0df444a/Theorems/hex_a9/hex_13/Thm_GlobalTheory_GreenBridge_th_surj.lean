-- Prove2me | Theorems.hex_a9.hex_13.Thm_GlobalTheory_GreenBridge_th_surj
-- name    : GlobalTheory.GreenBridge.th_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:33.160649+00:00
-- url     : https://prove2.me/theorems/a913e6ef-b946-5eee-b365-b72bfbfedb18
-- title:
--   Green Bridge: th surj
-- statement:
--   The Green Bridge construction uses the th surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean#L148-L160

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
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
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.GreenBridge.th_surj (L : LabelDatum g) {d : ℕ} (hd : 0 < d) (θ : (KK g d)ˣ →* ℂˣ) :
    ∃ x : Fbar g, x ^ (g ^ d - 1) = 1 ∧ θ = th L hd x := by sorry
