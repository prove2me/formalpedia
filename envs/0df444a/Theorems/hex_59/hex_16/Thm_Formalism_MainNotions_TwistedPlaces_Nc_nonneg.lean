-- Prove2me | Theorems.hex_59.hex_16.Thm_Formalism_MainNotions_TwistedPlaces_Nc_nonneg
-- name    : Formalism.MainNotions.TwistedPlaces.Nc_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:14.05291+00:00
-- url     : https://prove2.me/theorems/5916b2be-b27d-5227-8ed4-2ccf13aa2815
-- title:
--   Twisted Places: Nc nonneg
-- statement:
--   The Twisted Places construction uses the Nc nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1000-L1006
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1000-L1006

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.Nc_nonneg : 0 ≤ L.Nc := by sorry
