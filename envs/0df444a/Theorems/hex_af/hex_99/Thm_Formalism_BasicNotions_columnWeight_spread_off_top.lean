-- Prove2me | Theorems.hex_af.hex_99.Thm_Formalism_BasicNotions_columnWeight_spread_off_top
-- name    : Formalism.BasicNotions.columnWeight_spread_off_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:31.211625+00:00
-- url     : https://prove2.me/theorems/af9980fe-1076-40ff-a244-45201e42f626
-- title:
--   Basic Notions: column Weight spread off top
-- statement:
--   The Basic Notions construction uses the column Weight spread off top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L168-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L168-L180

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
variable {L : SizeData₂ D}

theorem Formalism.BasicNotions.columnWeight_spread_off_top (P : ParameterChoice' D L) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (ht : (D.eTau τ : D.R.GG) ∉ D.host.topPlaces) :
    ((((D.fm u).lam 0 τ).w (lamFst D) - ((D.fm u).lam 0 τ).w (lamLst D) : ℤ) : ℝ) ≤ 3 * L.Sc := by sorry
