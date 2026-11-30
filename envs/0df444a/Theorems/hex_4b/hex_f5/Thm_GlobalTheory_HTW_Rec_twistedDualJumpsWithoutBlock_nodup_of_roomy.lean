-- Prove2me | Theorems.hex_4b.hex_f5.Thm_GlobalTheory_HTW_Rec_twistedDualJumpsWithoutBlock_nodup_of_roomy
-- name    : GlobalTheory.HTW.Rec.twistedDualJumpsWithoutBlock_nodup_of_roomy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:55:22.047128+00:00
-- url     : https://prove2.me/theorems/4bf53e5a-d298-5fca-92b3-0ee5942d24c5
-- title:
--   Rec: twisted Dual Jumps Without Block nodup of roomy
-- statement:
--   The Rec construction uses the twisted Dual Jumps Without Block nodup of roomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualJumpsWithoutBlockNodupParameters.lean#L118-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualJumpsWithoutBlockNodupParameters.lean#L118-L149

import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineAtPlaces
import Definitions.hex_46.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsNotThickEmbedding
import Definitions.hex_de.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsAtThickEmbedding
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsWithoutBlockNodupParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.twistedDualJumpsWithoutBlock_nodup_of_roomy : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (g : D.R.GG) (s : Bool),
    Roomy L C → (jT2 (hcAt D g) j s).Nodup := by sorry
