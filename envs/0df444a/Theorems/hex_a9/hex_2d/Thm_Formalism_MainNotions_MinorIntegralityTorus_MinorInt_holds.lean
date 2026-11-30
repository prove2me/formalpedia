-- Prove2me | Theorems.hex_a9.hex_2d.Thm_Formalism_MainNotions_MinorIntegralityTorus_MinorInt_holds
-- name    : Formalism.MainNotions.MinorIntegralityTorus.MinorInt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:25.71015+00:00
-- url     : https://prove2.me/theorems/a92d7d2c-53bf-51ad-9457-86313c3c4d0b
-- title:
--   Minor Integrality Torus: Minor Int holds
-- statement:
--   The Minor Integrality Torus construction uses the Minor Int holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L154-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L154-L170

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.MinorIntegralityTorus.MinorInt_holds : Formalism.MainNotions.KTwoMinorIntegrality.MinorInt := by sorry
