-- Prove2me | Theorems.hex_4d.hex_6e.Thm_Formalism_MainNotions_flipOneThree_Pf_qtW_apply
-- name    : Formalism.MainNotions.flipOneThree.Pf.qtW_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:09.498284+00:00
-- url     : https://prove2.me/theorems/4d6ebaad-f97a-5fea-b1a3-096e3a93b247
-- title:
--   Pf: qt W apply
-- statement:
--   The Pf construction uses the qt W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L67-L90

import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
import Definitions.hex_8c.hex_58.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDbasisLemmas
import Definitions.hex_aa.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DPsiMonomialIwh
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

theorem Formalism.MainNotions.flipOneThree.Pf.qtW_apply (m : ℕ) (v : XY (m + 1) →₀ ℕ) (a' : Fin (m + 1)) :
    qtW m v a' + v (Sum.inr a') = v (Sum.inl a') + yDeg v := by sorry
