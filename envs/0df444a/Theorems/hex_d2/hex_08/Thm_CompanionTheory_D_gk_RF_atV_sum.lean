-- Prove2me | Theorems.hex_d2.hex_08.Thm_CompanionTheory_D_gk_RF_atV_sum
-- name    : CompanionTheory.D.gk.RF.atV_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:13.149014+00:00
-- url     : https://prove2.me/theorems/d208f1e5-314c-5bb0-a718-32b3f9a54781
-- title:
--   RF: at V sum
-- statement:
--   The RF construction uses the at V sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LocalPointData.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LocalPointData.lean#L14-L16

import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_6e.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictGen
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_ef.hex_ef.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LocalPointData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology Module
open scoped TensorProduct
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.Pf.Tau PIW.AdelClassFin

theorem CompanionTheory.D.gk.RF.atV_sum (I : AutInst) (v : InfinitePlace I.F) {d : ℕ} (a : Fin d → I.E) (w : Fin d → Fin I.n → I.E) :
    atV I v (∑ i, a i • w i) = ∑ i, I.φ v (a i) • atV I v (w i) := by sorry
