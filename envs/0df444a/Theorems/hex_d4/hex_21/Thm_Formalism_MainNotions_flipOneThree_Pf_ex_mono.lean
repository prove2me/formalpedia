-- Prove2me | Theorems.hex_d4.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_ex_mono
-- name    : Formalism.MainNotions.flipOneThree.Pf.ex_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:18.514107+00:00
-- url     : https://prove2.me/theorems/d4217d05-cdc3-514c-9260-c0a2ae2e3ef9
-- title:
--   Pf: ex mono
-- statement:
--   The Pf construction uses the ex mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L141-L146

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

theorem Formalism.MainNotions.flipOneThree.Pf.ex_mono {n' : ℕ} {TT : Finset (Fin n')} {f g : TT → ℕ} (h : ∀ s, f s ≤ g s) (s : Fin n') :
    ex f s ≤ ex g s := by sorry
