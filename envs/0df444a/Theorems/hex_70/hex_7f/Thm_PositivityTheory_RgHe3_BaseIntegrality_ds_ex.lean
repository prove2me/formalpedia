-- Prove2me | Theorems.hex_70.hex_7f.Thm_PositivityTheory_RgHe3_BaseIntegrality_ds_ex
-- name    : PositivityTheory.RgHe3.BaseIntegrality.ds_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:38.730307+00:00
-- url     : https://prove2.me/theorems/707ffe0d-ef6b-5cbf-b858-d1808555536d
-- title:
--   Base Integrality: ds ex
-- statement:
--   The Base Integrality construction uses the ds ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L48-L59

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality

theorem PositivityTheory.RgHe3.BaseIntegrality.ds_ex {m : ℕ} (ε : Fin m → Bool) (lam : Fin m → ℝ) (hl : Formalism.QuantumDeterminants.IsHCParam lam) (h : ℝ)
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : 8 * (m : ℝ) ^ 2 + 2 * m < h) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsDS ε lam σ := by sorry
