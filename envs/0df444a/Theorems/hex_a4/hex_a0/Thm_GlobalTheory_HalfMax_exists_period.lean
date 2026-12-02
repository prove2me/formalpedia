-- Prove2me | Theorems.hex_a4.hex_a0.Thm_GlobalTheory_HalfMax_exists_period
-- name    : GlobalTheory.HalfMax.exists_period
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:56.447922+00:00
-- url     : https://prove2.me/theorems/a4a0c68b-2ef4-531b-8ef2-57078ed7b74f
-- title:
--   Half Max: exists period
-- statement:
--   The Half Max construction uses the exists period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L130-L144

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
open GlobalTheory.HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HalfMax.exists_period (X : Data E r) (la : Wt X.Ψ r) :
    ∃ M : ℝ, 0 < M ∧ ∀ v ∈ X.Λ, herm X.Gm v v = 0 →
      ∃ γ ∈ X.Γ, X.χ la γ = 1 ∧
        ∀ τ : X.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = X.flowMat v τ (M : ℂ) := by sorry
