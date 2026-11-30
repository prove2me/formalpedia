-- Prove2me | Theorems.hex_d3.hex_42.Thm_Formalism_MainNotions_flipOneThree_Pf_dPsi_monomial_iwh
-- name    : Formalism.MainNotions.flipOneThree.Pf.dPsi_monomial_iwh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:58:56.257132+00:00
-- url     : https://prove2.me/theorems/d3428068-6f69-508b-85f4-2e2651a82d7c
-- title:
--   Pf: d Psi monomial iwh
-- statement:
--   The Pf construction uses the d Psi monomial iwh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean#L60-L65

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

theorem Formalism.MainNotions.flipOneThree.Pf.dPsi_monomial_iwh (K : Type) [Field K] (m : ℕ) (v : XY (m + 1) →₀ ℕ) (c : K) :
    IsWeightedHomogeneous (rowW (m + 1) (m + 1)) (deltaB K m (PsiXY K m (monomial v c))) (qtW m v) := by sorry
