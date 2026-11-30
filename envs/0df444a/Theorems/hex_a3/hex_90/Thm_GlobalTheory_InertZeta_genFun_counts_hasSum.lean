-- Prove2me | Theorems.hex_a3.hex_90.Thm_GlobalTheory_InertZeta_genFun_counts_hasSum
-- name    : GlobalTheory.InertZeta.genFun_counts_hasSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:19:34.252334+00:00
-- url     : https://prove2.me/theorems/a390d82e-99b6-4ee8-897c-7a86150bfe3b
-- title:
--   Inert Zeta: gen Fun counts has Sum
-- statement:
--   The Inert Zeta construction uses the gen Fun counts has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthCountGeneratingSeriesFormula.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthCountGeneratingSeriesFormula.lean#L10-L37

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_cd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthCountGeneratingSeriesFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
noncomputable section
open GlobalTheory GlobalTheory.InertZeta

theorem GlobalTheory.InertZeta.genFun_counts_hasSum {𝕜 : Type} [NormedField 𝕜] [CompleteSpace 𝕜] (c q N : ℕ) (x : 𝕜)
    (hx : ‖(q : 𝕜) ^ (N + 1) * x‖ < 1) :
    HasSum (fun j : ℕ => ((c * q ^ (2 * N * (j / 2) + j) : ℕ) : 𝕜) * x ^ j)
      (c * (1 + q * x) / (1 - ((q : 𝕜) ^ (N + 1) * x) ^ 2)) := by sorry
