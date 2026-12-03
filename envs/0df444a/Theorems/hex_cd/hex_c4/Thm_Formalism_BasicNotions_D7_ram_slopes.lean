-- Prove2me | Theorems.hex_cd.hex_c4.Thm_Formalism_BasicNotions_D7_ram_slopes
-- name    : Formalism.BasicNotions.D7.ram_slopes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:31:01.119872+00:00
-- url     : https://prove2.me/theorems/cdc4afbd-70ca-4fcb-8091-ed56a1240f65
-- title:
--   D7: ram slopes
-- statement:
--   The D7 construction uses the ram slopes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L59-L66

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.D7
variable (D : D7)

theorem Formalism.BasicNotions.D7.ram_slopes (u : D.what₂.Word) :
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).mu = (D.fm u).ramLat.mu ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).muMax = (D.fm u).ramLat.muMax ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).muMin = (D.fm u).ramLat.muMin ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).lcv = (D.fm u).ramLat.lcv ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).rank = (D.fm u).ramLat.rank := by sorry
