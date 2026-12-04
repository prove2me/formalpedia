-- Prove2me | Theorems.hex_95.hex_e1.Thm_P2M_Formalism_L2_S_Pv_Mom_BM_momF__gap_275bbe17c0e9
-- name    : P2M_Formalism_L2_S_Pv_Mom_BM_momF__gap_275bbe17c0e9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:42:04.553493+00:00
-- url     : https://prove2.me/theorems/95e1ca90-6b27-5e3f-a5d6-f2ea2eb122b7
-- title:
--   P2 M Formalism L2 S Pv Mom BM mom F  gap 275bbe17c0e9: P2 M Formalism L2 S Pv Mom BM mom F  gap 275bbe17c0e9
-- statement:
--   The P2 M Formalism L2 S Pv Mom BM mom F  gap 275bbe17c0e9 construction uses the P2 M Formalism L2 S Pv Mom BM mom F  gap 275bbe17c0e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/BesselSchurOfDec.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/BesselSchurOfDec.lean#L188-L191

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_52.hex_15.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.S.Pv.Mom.BM

theorem P2M_Formalism_L2_S_Pv_Mom_BM_momF__gap_275bbe17c0e9 (hJ : CompanionTheory.Lime.BM.UniqGap) (hBP : CompanionTheory.Lime.BM.BesselSplitLargeGap)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) :
    Formalism.MainNotions.S.Pv.Mom.MomF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«BM».«momF'_gap» := P2M_Formalism_L2_S_Pv_Mom_BM_momF__gap_275bbe17c0e9
