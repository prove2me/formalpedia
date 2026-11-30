-- Prove2me | Theorems.hex_8a.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_initial_level_mono_weights
-- name    : Formalism.MainNotions.flipOneThree.Pf.initial_level_mono_weights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:39.934225+00:00
-- url     : https://prove2.me/theorems/8ab3cf3e-8c9a-541b-b7cf-d618d22223f9
-- title:
--   Pf: initial level mono weights
-- statement:
--   The Pf construction uses the initial level mono weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L148-L152

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.initial_level_mono_weights (X : Dat) (K : Cst) {al be al' be' : X.TT → ℕ} (ha : ∀ s, al s ≤ al' s) (hb : ∀ s, be s ≤ be' s) :
    X.t0 K al be ≤ X.t0 K al' be' := by sorry
