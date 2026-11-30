-- Prove2me | Theorems.hex_4d.hex_6a.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_content_divisibility_clause
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.content_divisibility_clause
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:07:36.833287+00:00
-- url     : https://prove2.me/theorems/4d6af3e9-5c69-590f-8d3f-b891d50e16de
-- title:
--   Zeta Zero Free Region: content divisibility clause
-- statement:
--   The Zeta Zero Free Region construction uses the content divisibility clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ZetaZeroFreeRegion.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ZetaZeroFreeRegion.lean#L174-L176

import Mathlib
import Definitions.hex_95.hex_79.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationBoundaryCriterion
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Finset
open scoped Pointwise ComplexConjugate
open Classical

theorem Formalism.MainNotions.ZetaZeroFreeRegion.content_divisibility_clause : adm9 := by sorry
