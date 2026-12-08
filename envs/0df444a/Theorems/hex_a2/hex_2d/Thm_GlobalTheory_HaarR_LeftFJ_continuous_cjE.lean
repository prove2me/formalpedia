-- Prove2me | Theorems.hex_a2.hex_2d.Thm_GlobalTheory_HaarR_LeftFJ_continuous_cjE
-- name    : GlobalTheory.HaarR.LeftFJ.continuous_cjE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:46:51.50008+00:00
-- url     : https://prove2.me/theorems/a22d7961-de93-58ec-8e85-812082924f4b
-- title:
--   Left FJ: continuous cj E
-- statement:
--   The Left FJ construction uses the continuous cj E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsMulLeftInvariantMapLevyProductMapToFourierJaco.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsMulLeftInvariantMapLevyProductMapToFourierJaco.lean#L61-L66

import Mathlib
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdRFJCoe
import Definitions.hex_7b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjByColumnUnipotentPreservesUnipotentHaarStatement
import Definitions.hex_7c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMulLeftInvariantMapLevyProductMapToFourierJaco
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance high] GlobalTheory.SplitWeil.matrixMeasurableSpace
open GlobalTheory.HaarR
noncomputable section
open GlobalTheory GlobalTheory.HaarR GlobalTheory.HaarR.LeftFJ
open GlobalTheory.RootEx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}

theorem GlobalTheory.HaarR.LeftFJ.continuous_cjE (ρ : ℕ) (h1 : 1 ≤ ρ) (h2 : ρ < c) :
    Continuous fun x : (n → k) × N k n c (ρ + 1) => cjE ρ h1 h2 x.1 x.2 := by sorry
