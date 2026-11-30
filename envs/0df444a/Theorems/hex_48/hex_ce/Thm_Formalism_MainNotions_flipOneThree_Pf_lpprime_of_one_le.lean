-- Prove2me | Theorems.hex_48.hex_ce.Thm_Formalism_MainNotions_flipOneThree_Pf_lpprime_of_one_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.lpprime_of_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:11:27.915144+00:00
-- url     : https://prove2.me/theorems/48ce0180-150e-4c58-ae81-9d018facaf2a
-- title:
--   Pf: lpprime of one le
-- statement:
--   The Pf construction uses the lpprime of one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L131-L139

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

theorem Formalism.MainNotions.flipOneThree.Pf.lpprime_of_one_le {p n' : ℕ} (R : RS p n') {m : ℕ} (r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ) (t D : ℕ)
    (κ : ℝ) (cStar : ℕ) (hc : 4 * (D + 1) ≤ cStar) (hκ : 1 ≤ κ) :
    LPprime (W := R.W) p n' R.ι R.σ R.w r lam0 t D κ cStar := by sorry
