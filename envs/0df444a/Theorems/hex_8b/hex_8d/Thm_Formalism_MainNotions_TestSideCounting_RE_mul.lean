-- Prove2me | Theorems.hex_8b.hex_8d.Thm_Formalism_MainNotions_TestSideCounting_RE_mul
-- name    : Formalism.MainNotions.TestSideCounting.RE_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:33.133944+00:00
-- url     : https://prove2.me/theorems/8b8d9398-1390-4414-9532-206dae469455
-- title:
--   Test Side Counting: RE mul
-- statement:
--   The Test Side Counting construction uses the RE mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/MemHdIff.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/MemHdIff.lean#L40-L44

import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.RE_mul (K : Type) [CommRing K] (k : ℕ) (a b : Fin k) (f g : MvPolynomial (Fin k × Fin k) K) :
    RE K k a b (f * g) = RE K k a b f * g + f * RE K k a b g := by sorry
