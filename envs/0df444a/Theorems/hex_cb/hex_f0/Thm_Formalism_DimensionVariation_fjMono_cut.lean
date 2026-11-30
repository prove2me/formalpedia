-- Prove2me | Theorems.hex_cb.hex_f0.Thm_Formalism_DimensionVariation_fjMono_cut
-- name    : Formalism.DimensionVariation.fjMono_cut
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:10:24.115511+00:00
-- url     : https://prove2.me/theorems/cbf08b8f-a3be-4f48-a3fe-fd01befc6009
-- title:
--   Dimension Variation: fj Mono cut
-- statement:
--   The Dimension Variation construction uses the fj Mono cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaSupremumBounds/GaussianShiftBounds/FockJet.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaSupremumBounds/GaussianShiftBounds/FockJet.lean#L191-L201

import Mathlib
import Definitions.hex_46.hex_7e.Def_Formalism_ThetaSupremumBounds_StatementA
import Definitions.hex_ce.hex_c1.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_FockJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate Real Nat
noncomputable section
open Formalism Formalism.DimensionVariation

theorem Formalism.DimensionVariation.fjMono_cut {κ : Type} [Fintype κ] (N : ℕ) (a : κ → ℕ) (u : κ → ℂ) :
    ‖fjChiP N u * mono u a‖ ≤ ‖mono (fun _ : κ => (N : ℂ)) a‖ := by sorry
