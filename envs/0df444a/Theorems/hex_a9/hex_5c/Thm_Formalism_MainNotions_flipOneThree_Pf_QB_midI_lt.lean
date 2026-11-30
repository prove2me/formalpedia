-- Prove2me | Theorems.hex_a9.hex_5c.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_midI_lt
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.midI_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:57:18.92803+00:00
-- url     : https://prove2.me/theorems/a95cbf54-6a60-5f3a-a56d-a97026d9ccaf
-- title:
--   QB: mid I lt
-- statement:
--   The QB construction uses the mid I lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L20-L23

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.QB.midI_lt (r : ℕ) {i j : Fin r} (h : i < j) : midI r i < midI r j := by sorry
