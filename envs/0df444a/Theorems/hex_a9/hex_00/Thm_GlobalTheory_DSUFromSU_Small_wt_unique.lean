-- Prove2me | Theorems.hex_a9.hex_00.Thm_GlobalTheory_DSUFromSU_Small_wt_unique
-- name    : GlobalTheory.DSUFromSU.Small.wt_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:06.801948+00:00
-- url     : https://prove2.me/theorems/a900577b-ce92-59e1-8dac-783f744ec3e6
-- title:
--   Small: wt unique
-- statement:
--   The Small construction uses the wt unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L35-L53

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DSUFromSU GlobalTheory.DSUFromSU.Small
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open GlobalTheory.Dec (IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)

theorem GlobalTheory.DSUFromSU.Small.wt_unique {n : ℕ} (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)) {ν ν' : Fin n → ℝ}
    {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (h : IsWtOn (Kset ε) σ ν v) (h' : IsWtOn (Kset ε) σ ν' v') : ν = ν' := by sorry
