-- Prove2me | Theorems.hex_a0.hex_82.Thm_Formalism_MainNotions_flipOneThree_Pf_tw_p
-- name    : Formalism.MainNotions.flipOneThree.Pf.tw_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:32.504526+00:00
-- url     : https://prove2.me/theorems/a08251b3-71df-59df-9749-1d01707be7ad
-- title:
--   Pf: tw p
-- statement:
--   The Pf construction uses the tw p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L81-L84

import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.tw_p (s : ℕ) {k : ℕ} (x : Fin k → R.Qq) (i : Fin k) :
    twistVec R.ι R.σ s ((p : R.W) • x) i = (p : R.Kf) * R.ι ((R.σ ^ s) (x i)) := by sorry
