-- Prove2me | Theorems.hex_58.hex_0a.Thm_Formalism_MainNotions_flipOneThree_Pf_pd_aeval_scale
-- name    : Formalism.MainNotions.flipOneThree.Pf.pd_aeval_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:01:59.952974+00:00
-- url     : https://prove2.me/theorems/580a0a96-3871-5337-8238-b063a1180c68
-- title:
--   Pf: pd aeval scale
-- statement:
--   The Pf construction uses the pd aeval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L97-L108

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)

theorem Formalism.MainNotions.flipOneThree.Pf.pd_aeval_scale {σ B : Type} [Fintype σ] [CommRing B] [Algebra A B] (c : B) (z : σ → B) (d : ℕ)
    (g : MvPolynomial σ A) (hg : g.IsHomogeneous d) : aeval (fun i => c * z i) g = c ^ d * aeval z g := by sorry
