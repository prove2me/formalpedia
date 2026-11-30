-- Prove2me | Theorems.hex_a1.hex_0b.Thm_Formalism_MainNotions_flipOneThree_Pf_flatW_off
-- name    : Formalism.MainNotions.flipOneThree.Pf.flatW_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:27.775789+00:00
-- url     : https://prove2.me/theorems/a10b009f-f827-5620-91e8-5c738633ebe1
-- title:
--   Pf: flat W off
-- statement:
--   The Pf construction uses the flat W off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L53-L56

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.flatW_off {n' : ℕ} (m : ℕ) {TT : Finset (Fin n')} (al be : TT → ℕ) (s : Fin n') (hs : s ∉ TT) :
    flatW m al be s = 0 := by sorry
