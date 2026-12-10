-- Prove2me | Theorems.hex_97.hex_58.Thm_Formalism_MainNotions_Proposition5Numerics_offT_add
-- name    : Formalism.MainNotions.Proposition5Numerics.offT_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T04:52:18.458275+00:00
-- url     : https://prove2.me/theorems/97584859-b935-53f1-9ce3-977a26a6bbcb
-- title:
--   Proposition5 Numerics: off T add
-- statement:
--   The Proposition5 Numerics construction uses the off T add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L32-L32

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {ι : Type*} {n : ℕ} (T : Set ι)

theorem Formalism.MainNotions.Proposition5Numerics.offT_add (a b : ι × Fin n →₀ ℕ) : offT T (a + b) = offT T a + offT T b := by sorry
