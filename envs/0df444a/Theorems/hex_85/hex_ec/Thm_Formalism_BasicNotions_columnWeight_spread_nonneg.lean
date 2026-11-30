-- Prove2me | Theorems.hex_85.hex_ec.Thm_Formalism_BasicNotions_columnWeight_spread_nonneg
-- name    : Formalism.BasicNotions.columnWeight_spread_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:50.30671+00:00
-- url     : https://prove2.me/theorems/85ecd9a8-cc2c-45ad-bb49-bd9734df5fba
-- title:
--   Basic Notions: column Weight spread nonneg
-- statement:
--   The Basic Notions construction uses the column Weight spread nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L151-L154

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}

theorem Formalism.BasicNotions.columnWeight_spread_nonneg (u : D.what₂.Word) (τ : D.what₂.Tau) :
    0 ≤ ((D.fm u).lam 0 τ).w (lamFst D) - ((D.fm u).lam 0 τ).w (lamLst D) := by sorry
