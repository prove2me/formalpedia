-- Prove2me | Theorems.hex_88.hex_5e.Thm_Formalism_MainNotions_Inhab_tnorm_of
-- name    : Formalism.MainNotions.Inhab.tnorm_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:11:49.763208+00:00
-- url     : https://prove2.me/theorems/885e08d9-2efd-5092-b8de-9a9b3d557829
-- title:
--   Inhab: tnorm of
-- statement:
--   The Inhab construction uses the tnorm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L30-L46

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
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

theorem Formalism.MainNotions.Inhab.tnorm_of (x y : ℤ) (T M : ℕ) (hT : (T : ℤ) = (1 + M * x) ^ 2 + H.d * (M * y) ^ 2)
    (hM : M = H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2) : TNorm H T := by sorry
