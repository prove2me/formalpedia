-- Prove2me | Theorems.hex_a0.hex_31.Thm_Formalism_MainStatements_RowRest_pi_smul
-- name    : Formalism.MainStatements.RowRest.pi_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:16:04.1729+00:00
-- url     : https://prove2.me/theorems/a03171e5-e026-55c9-a6b8-e3518e4866e0
-- title:
--   Row Rest: pi smul
-- statement:
--   The Row Rest construction uses the pi smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/CovarianceFormula.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/CovarianceFormula.lean#L85-L91

import Definitions.hex_77.hex_25.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_MeasConjM
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
import Definitions.hex_54.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoordCovolOf
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Definitions.hex_90.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibC
import Definitions.hex_4e.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRc
import Definitions.hex_2f.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RefNBoxHolds
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_99.hex_bf.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_CovarianceFormula
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj.InfCut
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainStatements.RowRest.pi_smul {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by sorry
