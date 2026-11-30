-- Prove2me | Theorems.hex_69.hex_6b.Thm_PositivityTheory_RgHe3_DescentAux_main
-- name    : PositivityTheory.RgHe3.DescentAux.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:27.576844+00:00
-- url     : https://prove2.me/theorems/696b88e5-ec16-5358-8ef7-5bc2f74db37d
-- title:
--   Descent Aux: main
-- statement:
--   The Descent Aux construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L36-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L36-L84

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_63.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FrobeniusSpanDescent_CasimirAndRootBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.DescentAux
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.DescentAux.main (hSq : SqId) (hK : KIrrEx) (hD : Drop) (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (N : Submodule ℂ M) (hN : Stab E N) (μ L : Fin n → ℝ) (R τ s : ℝ) (J : ℕ) (w : ℝ)
    (hR : ∀ y ∈ N, (casValK ε L - R) * ‖y‖ ^ 2 ≤ (⟪casimir E y, y⟫_ℂ).re)
    (hτ : ∀ a b, a < b → τ ≤ μ a - μ b) (hJ : R < J * w)
    (hw : w ≤ 2 * (τ - 2 * (s + J)) - 2 * n - 2) :
    ∀ k : ℕ, k ≤ J → ∀ (L' : Fin n → ℝ), ∀ y ∈ N, y ≠ 0 → KFin ε E y → IsKHWVec ε E L' y →
      (∀ a, |L' a - μ a| ≤ s + ((J : ℝ) - (k : ℝ))) → casValK ε L' ≤ casValK ε L - ((J : ℝ) - (k : ℝ)) * w →
      ∃ (L'' : Fin n → ℝ) (V : Submodule ℂ M), (∀ a, |L'' a - μ a| ≤ s + J) ∧ IsKIrrHW ε E L'' V ∧
        NoDown ε E L'' V := by sorry
