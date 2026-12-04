-- Prove2me | Theorems.hex_91.hex_57.Thm_CompanionTheory_D_gk_RF_dense_bdd
-- name    : CompanionTheory.D.gk.RF.dense_bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:19.54282+00:00
-- url     : https://prove2.me/theorems/915760da-9693-54cb-9ef7-7e343991fc26
-- title:
--   RF: dense bdd
-- statement:
--   The RF construction uses the dense bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RowsFinDimOf.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RowsFinDimOf.lean#L15-L23

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
import Definitions.hex_3b.hex_c8.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RowsFinDimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
open scoped ENNReal InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef Formalism.L2.SG.Pf Formalism.MainNotions.LeviCoordinates

theorem CompanionTheory.D.gk.RF.dense_bdd {X : Type} [MeasurableSpace X] (μ : Measure X) :
    Dense {F : Lp ℂ 2 μ | ∃ M : ℝ, ∀ᵐ x ∂μ, ‖(F : X → ℂ) x‖ ≤ M} := by sorry
