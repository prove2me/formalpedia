-- Prove2me | Theorems.hex_90.hex_5b.Thm_GlobalTheory_FibreAtTau_isHaarSub_map_closedEmb
-- name    : GlobalTheory.FibreAtTau.isHaarSub_map_closedEmb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T04:55:46.74642+00:00
-- url     : https://prove2.me/theorems/905b51df-8aa2-59ae-9d8d-e9f5c48fd40c
-- title:
--   Fibre At Tau: is Haar Sub map closed Emb
-- statement:
--   The Fibre At Tau construction uses the is Haar Sub map closed Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsClosedParabolicSubgroups.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsClosedParabolicSubgroups.lean#L25-L43

import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_4a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlacStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalAtRealPlaceCommuteInfTrivialStatement
import Definitions.hex_4d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalEqAtRealPlaceMulTrivialAtPlaceStatement
import Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelIndicatorTestFunctionFactorAtRealPlaceStatement
import Definitions.hex_c3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealComponentFrameHomUnitaryDiagStatement
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingRealComponentUnipotentRadicalStatement
import Definitions.hex_2e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClosedParabolicSubgroups
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FibreAtTau
open GlobalTheory.FibreAtTau
variable {D : D7}

theorem GlobalTheory.FibreAtTau.isHaarSub_map_closedEmb {H G : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (ι : H →* G) (hι : Topology.IsClosedEmbedding ι) (N : Subgroup H)
    (hN : IsClosed (N : Set H)) (ν : Measure H) (hν : GlobalTheory.Dec.IsHaarSub (N : Set H) ν) :
    GlobalTheory.Dec.IsHaarSub ((N.map ι : Subgroup G) : Set G) (ν.map ι) := by sorry
