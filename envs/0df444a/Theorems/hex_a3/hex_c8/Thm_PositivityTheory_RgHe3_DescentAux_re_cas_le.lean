-- Prove2me | Theorems.hex_a3.hex_c8.Thm_PositivityTheory_RgHe3_DescentAux_re_cas_le
-- name    : PositivityTheory.RgHe3.DescentAux.re_cas_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:28.590461+00:00
-- url     : https://prove2.me/theorems/a3c8c982-0e12-5a09-9804-22de31563edf
-- title:
--   Descent Aux: re cas le
-- statement:
--   The Descent Aux construction uses the re cas le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FrobeniusSpanDescent/CasimirAndRootBounds.lean#L18-L29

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

theorem PositivityTheory.RgHe3.DescentAux.re_cas_le (hSq : SqId) (hE : IsGlRep E) (hU : IsInfUnitary ε E) {L : Fin n → ℝ} {y : M}
    (hy : IsKHWVec ε E L y) : (⟪casimir E y, y⟫_ℂ).re ≤ casValK ε L * ‖y‖ ^ 2 := by sorry
