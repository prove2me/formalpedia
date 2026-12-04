-- Prove2me | Theorems.hex_ae.hex_ed.Thm_Formalism_MainNotions_TestSideCounting_topW_lam
-- name    : Formalism.MainNotions.TestSideCounting.topW_lam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:28:00.830629+00:00
-- url     : https://prove2.me/theorems/aeed1eb9-28de-559c-8c06-53d65129a1d7
-- title:
--   Test Side Counting: top W lam
-- statement:
--   The Test Side Counting construction uses the top W lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoTopStepOfPair.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoTopStepOfPair.lean#L9-L17

import Definitions.hex_1d.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.topW_lam {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) :
    topW TT lam0 = flW (dT TT lam0) + topW TT (restW TT lam0) := by sorry
