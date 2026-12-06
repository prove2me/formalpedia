-- Prove2me | Theorems.hex_92.hex_65.Thm_GlobalTheory_CovDom_formallyUnramified_host
-- name    : GlobalTheory.CovDom.formallyUnramified_host
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:22.955162+00:00
-- url     : https://prove2.me/theorems/9265103b-d145-5ab0-9bb8-6b00e8a53a6b
-- title:
--   Cov Dom: formally Unramified host
-- statement:
--   The Cov Dom construction uses the formally Unramified host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedFundDomainVolumeClassical.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedFundDomainVolumeClassical.lean#L24-L34

import Mathlib
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_c6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentRadicalRealPointsStatement
import Definitions.hex_99.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolEqPf
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_4d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConcreteGramHermitianNondegenerateLatticeSelfDuaStatement
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegralityStatement
import Definitions.hex_01.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdaptedStatement
import Definitions.hex_c5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstantsStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImageStatement
import Definitions.hex_d4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImageStatement
import Definitions.hex_e0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoordsStatement
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRealPointsBijectiveMultiplicativeStatement
import Definitions.hex_d0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFundDomainVolumeClassical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.CovDom
open Formalism.L2.SG.PoincareInHH.PoincareSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CovDom.formallyUnramified_host (D : D7) : Algebra.FormallyUnramified (𝓞 D.host.F) (𝓞 D.host.E) := by sorry
