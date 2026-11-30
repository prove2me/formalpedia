-- Prove2me | Theorems.hex_97.hex_12.Thm_Formalism_MainNotions_Pf14_isFlat_flW
-- name    : Formalism.MainNotions.Pf14.isFlat_flW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:49.84114+00:00
-- url     : https://prove2.me/theorems/9712f4d1-bedd-5735-a8d7-5f4d80a53230
-- title:
--   Pf14: is Flat fl W
-- statement:
--   The Pf14 construction uses the is Flat fl W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FlatSrc.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FlatSrc.lean#L13-L26

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_00.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FlatSrc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial

theorem Formalism.MainNotions.Pf14.isFlat_flW {n' m : ℕ} (d : Fin n' → ℕ) : IsFlat (m := m) (vecE n') d (flW d) := by sorry
