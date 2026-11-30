-- Prove2me | Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_monoAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.monoAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:23:07.998654+00:00
-- url     : https://prove2.me/theorems/c60aba8b-c933-5dba-bd14-daa8d8ca7acc
-- title:
--   Pf: mono At
-- statement:
--   The Pf construction uses the mono At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/MapFloorMono.lean#L31-L40

import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.monoAt : MonoAt := by sorry
