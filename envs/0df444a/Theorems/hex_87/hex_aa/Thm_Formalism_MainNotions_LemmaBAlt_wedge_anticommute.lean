-- Prove2me | Theorems.hex_87.hex_aa.Thm_Formalism_MainNotions_LemmaBAlt_wedge_anticommute
-- name    : Formalism.MainNotions.LemmaBAlt.wedge_anticommute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:45:38.197421+00:00
-- url     : https://prove2.me/theorems/87aaf233-b778-4af3-b09f-6bf6de9ac4cc
-- title:
--   Lemma BAlt: wedge anticommute
-- statement:
--   The Lemma BAlt construction uses the wedge anticommute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L525-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L525-L537

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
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
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.wedge_anticommute (a b : Fin n) : exteriorWedge P a * exteriorWedge P b = -(exteriorWedge P b * exteriorWedge P a) := by sorry
