-- Prove2me | Theorems.hex_4c.hex_65.Thm_GlobalTheory_HaarFJInt_uni_colE
-- name    : GlobalTheory.HaarFJInt.uni_colE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:06:14.612799+00:00
-- url     : https://prove2.me/theorems/4c6548a4-a3f6-5fdb-a7d4-ccbaad74342f
-- title:
--   Haar FJInt: uni col E
-- statement:
--   The Haar FJInt construction uses the uni col E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevyProductMapToFourierJacobiPreimageIntegralGL.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevyProductMapToFourierJacobiPreimageIntegralGL.lean#L30-L38

import Mathlib
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdRFJCoe
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevyProductMapToFourierJacobiPreimageIntegralGL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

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
open GlobalTheory GlobalTheory.HaarFJInt
open GlobalTheory.RootEx.Radical
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}

theorem GlobalTheory.HaarFJInt.uni_colE (ρ : ℕ) (β : n → k) : Uni (midLev c ρ) (colE c (ρ + 1) β).val := by sorry
