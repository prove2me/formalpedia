-- Prove2me | Theorems.hex_be.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_subCoeffP
-- name    : Formalism.MainNotions.flipOneThree.Pf.subCoeffP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:03:51.339247+00:00
-- url     : https://prove2.me/theorems/be0c1811-a4e4-5a8d-925f-7eb1dc79b708
-- title:
--   Pf: sub Coeff P
-- statement:
--   The Pf construction uses the sub Coeff P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubCoeffP.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubCoeffP.lean#L59-L59

import Definitions.hex_17.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_RowActTransv
import Definitions.hex_31.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamAddC
import Definitions.hex_af.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubCoeffP
import Theorems.hex_30.hex_6f.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_subCoeffP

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.flipOneThree.Pf.QB

theorem Formalism.MainNotions.flipOneThree.Pf.subCoeffP : SubCoeffP := by sorry
