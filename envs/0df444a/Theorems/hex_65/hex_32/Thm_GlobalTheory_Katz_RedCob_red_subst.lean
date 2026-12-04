-- Prove2me | Theorems.hex_65.hex_32.Thm_GlobalTheory_Katz_RedCob_red_subst
-- name    : GlobalTheory.Katz.RedCob.red_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:26.049328+00:00
-- url     : https://prove2.me/theorems/6532250f-18cc-5969-8067-c7990a20cf25
-- title:
--   Red Cob: red subst
-- statement:
--   The Red Cob construction uses the red subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionCommutesFormalGroupLawCoboundaries.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionCommutesFormalGroupLawCoboundaries.lean#L19-L22

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubst
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundaries
import Theorems.hex_04.hex_ba.Thm_GlobalTheory_Katz_red_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.RedCob
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ τ : Type} {d : ℕ}
variable [PerfectRing k p]

theorem GlobalTheory.Katz.RedCob.red_subst [Finite σ] {u : σ → MvPowerSeries τ (Fr p k)} {u' : σ → MvPowerSeries τ k}
    (h : Pt p u u') {f : MvPowerSeries σ (Fr p k)} {f' : MvPowerSeries σ k} (hf : Red p f f') :
    Red p (subst u f) (subst u' f') := by sorry
