-- Prove2me | Theorems.hex_d1.hex_f5.Thm_Formalism_L2_SG_Closed_IsSplitRow_holds
-- name    : Formalism.L2.SG.Closed.IsSplitRow_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:41.50323+00:00
-- url     : https://prove2.me/theorems/d1f5acc8-bba3-57ba-98f3-f67fdd95303e
-- title:
--   Closed: Is Split Row holds
-- statement:
--   The Closed construction uses the Is Split Row holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/GenericRatioOfBoundHolds.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/GenericRatioOfBoundHolds.lean#L82-L84

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_ee.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolic
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_06.hex_80.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DCRelEquiv
import Definitions.hex_8e.hex_42.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermCarrierStable
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_22.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdCellInS
import Definitions.hex_75.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InSClassConst
import Definitions.hex_e9.hex_cc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InSRelevant
import Definitions.hex_1c.hex_b6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PairCorankPos
import Definitions.hex_12.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalEquivGen
import Definitions.hex_f5.hex_aa.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalarEquivalenceHermitianSpace
import Definitions.hex_e7.hex_6d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BetaModX
import Definitions.hex_18.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
import Definitions.hex_4a.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalarPairDr
import Definitions.hex_22.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GGCardUni
import Definitions.hex_79.hex_8a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GGConvScalar
import Definitions.hex_8a.hex_50.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GGGenRatio
import Definitions.hex_1b.hex_8e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GGMatBound
import Definitions.hex_99.hex_e0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GGMirBound
import Definitions.hex_23.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WhitFunctDual
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_28.hex_75.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BetaIndep
import Definitions.hex_ec.hex_24.Def_Formalism_PadicSubsetSums_StableGradedCounts_MemBesselSetZeroIffUpperTriangular
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.IsSplitRow_holds (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V) (hΛ : IsRowLat D F0 Λ) :
    Formalism.L2.SG.Saturated.IsSplitRow D F0 Λ := by sorry
