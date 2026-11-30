-- Prove2me | Theorems.hex_8c.hex_d0.Thm_GlobalTheory_ExtRes_term_generic
-- name    : GlobalTheory.ExtRes.term_generic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:37.451967+00:00
-- url     : https://prove2.me/theorems/8cd0c744-23cc-40ae-8a7e-085495684ace
-- title:
--   Ext Res: term generic
-- statement:
--   The Ext Res construction uses the term generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L42-L59

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.ExtRes

theorem GlobalTheory.ExtRes.term_generic {k : ℕ} {K : Type} (M : Finset K) (Ls : Finset (A0 k)) (v l : K → A0 k) (r : K → ℝ)
    (hl : ∀ a ∈ M, l a ∈ Ls) (hv : ∀ a ∈ M, v a = r a • l a) (hinj : Set.InjOn l M)
    (c : ℂ) (x : A0 k) (hx : ∀ a ∈ M, ⟪x, v a⟫_ℝ ≠ 0) :
    c * ((∏ a ∈ M, (r a : ℂ))⁻¹ * ∏ l' ∈ Ls \ M.image l, (⟪x, l'⟫_ℝ : ℂ)) =
      (∏ l' ∈ Ls, (⟪x, l'⟫_ℝ : ℂ)) * (c * ∏ a ∈ M, (⟪x, v a⟫_ℝ : ℂ)⁻¹) := by sorry
