-- Prove2me | Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_Inhab_conj_bE
-- name    : Formalism.MainNotions.Inhab.conj_bE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:08.699843+00:00
-- url     : https://prove2.me/theorems/aeb166b2-cf4e-50ee-81de-72916be6e200
-- title:
--   Inhab: conj b E
-- statement:
--   The Inhab construction uses the conj b E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L13-L17

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Inhab.conj_bE : H.conj (H.sqd) = - H.sqd := by sorry
