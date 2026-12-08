-- Prove2me | Theorems.hex_73.hex_b9.Thm_Formalism_MainNotions_TestSideCounting_nd_op
-- name    : Formalism.MainNotions.TestSideCounting.nd_op
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:17:36.174221+00:00
-- url     : https://prove2.me/theorems/73b907ea-0c99-5413-bc8b-c09272c8690d
-- title:
--   Test Side Counting: nd op
-- statement:
--   The Test Side Counting construction uses the nd op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormDegUniv.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormDegUniv.lean#L63-L71

import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}

theorem Formalism.MainNotions.TestSideCounting.nd_op (r T : ℕ) (v v' : TV n' k) {P : MvPolynomial (TV n' k) R} (hP : P ∈ NDsub R n' k r T) :
    X v * pderiv v' P ∈ NDsub R n' k r (T + 1) := by sorry
