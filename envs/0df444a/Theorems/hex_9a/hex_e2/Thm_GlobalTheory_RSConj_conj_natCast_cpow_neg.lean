-- Prove2me | Theorems.hex_9a.hex_e2.Thm_GlobalTheory_RSConj_conj_natCast_cpow_neg
-- name    : GlobalTheory.RSConj.conj_natCast_cpow_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:08.656382+00:00
-- url     : https://prove2.me/theorems/9ae21733-92f1-50de-a86e-7c9b39761c8b
-- title:
--   RSConj: conj nat Cast cpow neg
-- statement:
--   The RSConj construction uses the conj nat Cast cpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapReal.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapReal.lean#L22-L28

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_5c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
noncomputable section
open GlobalTheory GlobalTheory.RSConj

theorem GlobalTheory.RSConj.conj_natCast_cpow_neg (q : ℕ) (x : ℝ) :
    starRingEnd ℂ ((q : ℂ) ^ (-(x : ℂ))) = (q : ℂ) ^ (-(x : ℂ)) := by sorry
