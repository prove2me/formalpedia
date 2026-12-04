-- Prove2me | Theorems.hex_be.hex_d9.Thm_Formalism_BasicNotions_LatCmp_sizeDataLat_of_latDefs
-- name    : Formalism.BasicNotions.LatCmp.sizeDataLat_of_latDefs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:45.478052+00:00
-- url     : https://prove2.me/theorems/bed99642-f0dd-5ec7-b962-ff85e92cedce
-- title:
--   Lat Cmp: size Data Lat of lat Defs
-- statement:
--   The Lat Cmp construction uses the size Data Lat of lat Defs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1238-L1242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1238-L1242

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
open Formalism.BasicNotions.LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)

theorem Formalism.BasicNotions.LatCmp.sizeDataLat_of_latDefs {L : SizeData₂ D} (hT : GatTies D) (X : Inst D L) (Y : LatInst D) (K : Consts) (hNu : DV.NuDef D L)
    (hl : LatDefs D L X Y K c) (hun : NuUnserved X K) (hd : c.NPDesc X Y K)
    (w : D.what₂.places.Pl) : LatticeLengthsAtPlace X Y K w := by sorry
