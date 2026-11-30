-- Prove2me | Theorems.hex_51.hex_58.Thm_Formalism_MainNotions_LemmaBAlt_lt_succ_set_eq_le_set
-- name    : Formalism.MainNotions.LemmaBAlt.lt_succ_set_eq_le_set
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:32.630232+00:00
-- url     : https://prove2.me/theorems/51581076-9e60-5695-898b-b0e1959cb952
-- title:
--   Lemma BAlt: lt succ set eq le set
-- statement:
--   The Lemma BAlt construction uses the lt succ set eq le set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L273-L276

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.lt_succ_set_eq_le_set (i : Fin N) : {j : Fin N | j.val < i.succ.val} = {j : Fin N | j ≤ i} := by sorry
