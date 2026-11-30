-- Prove2me | Theorems.hex_5d.hex_ef.Thm_GlobalTheory_FlagHook_iterate_pderiv_sum
-- name    : GlobalTheory.FlagHook.iterate_pderiv_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:33:51.161468+00:00
-- url     : https://prove2.me/theorems/5def9fc4-3e81-4ceb-bf8e-a6017df334d5
-- title:
--   Flag Hook: iterate pderiv sum
-- statement:
--   The Flag Hook construction uses the iterate pderiv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBound.lean#L14-L18

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook

theorem GlobalTheory.FlagHook.iterate_pderiv_sum {σ κ : Type} (i : σ) (n : ℕ) (S : Finset κ) (P : κ → MvPolynomial σ ℝ) :
    (pderiv i)^[n] (∑ k ∈ S, P k) = ∑ k ∈ S, (pderiv i)^[n] (P k) := by sorry
