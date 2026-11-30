-- Prove2me | Theorems.hex_4b.hex_30.Thm_GlobalTheory_ExtRes_term_residue
-- name    : GlobalTheory.ExtRes.term_residue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:36.257339+00:00
-- url     : https://prove2.me/theorems/4b30e619-688c-4e83-bdb9-6cf7d3b768c0
-- title:
--   Ext Res: term residue
-- statement:
--   The Ext Res construction uses the term residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L61-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L61-L122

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

theorem GlobalTheory.ExtRes.term_residue {k : ℕ} {K : Type} [DecidableEq K] (M : Finset K) (Ls : Finset (A0 k)) (v l : K → A0 k) (r : K → ℝ)
    (hl : ∀ a ∈ M, l a ∈ Ls) (hv : ∀ a ∈ M, v a = r a • l a) (hr : ∀ a ∈ M, r a ≠ 0)
    (hinj : Set.InjOn l M) (hLs : ∀ b ∈ Ls, ∀ b' ∈ Ls, b ≠ b' → ∀ t : ℝ, b' ≠ t • b)
    (c : ℂ) (l0 : A0 k) (hl0 : l0 ∈ Ls) (hl00 : l0 ≠ 0) (x : A0 k) (hx0 : ⟪x, l0⟫_ℝ = 0)
    (hx : ∀ l' ∈ Ls.erase l0, ⟪x, l'⟫_ℝ ≠ 0) :
    c * ((∏ a ∈ M, (r a : ℂ))⁻¹ * ∏ l' ∈ Ls \ M.image l, (⟪x, l'⟫_ℝ : ℂ)) =
      ((⟪l0, l0⟫_ℝ : ℂ) * ∏ l' ∈ Ls.erase l0, (⟪x, l'⟫_ℝ : ℂ)) *
        ∑ a ∈ M.filter (fun a => ∃ t : ℝ, v a = t • l0),
          c * ((⟪v a, l0⟫_ℝ : ℂ)⁻¹ * ∏ a' ∈ M.erase a, (⟪x, v a'⟫_ℝ : ℂ)⁻¹) := by sorry
