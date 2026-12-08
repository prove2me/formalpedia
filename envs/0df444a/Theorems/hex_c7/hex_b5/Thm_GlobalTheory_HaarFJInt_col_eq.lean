-- Prove2me | Theorems.hex_c7.hex_b5.Thm_GlobalTheory_HaarFJInt_col_eq
-- name    : GlobalTheory.HaarFJInt.col_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:04:36.226317+00:00
-- url     : https://prove2.me/theorems/c7b58978-d4ef-50f3-87b3-499c3849522d
-- title:
--   Haar FJInt: col eq
-- statement:
--   The Haar FJInt construction uses the col eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevyProductMapToFourierJacobiPreimageIntegralGL.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevyProductMapToFourierJacobiPreimageIntegralGL.lean#L105-L113

import Mathlib
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdRFJCoe
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevyProductMapToFourierJacobiPreimageIntegralGL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_col_eq
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_04.hex_3c.Thm_P2M_PI_MirrorSection__col_eq_524aef35e814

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

theorem GlobalTheory.HaarFJInt.col_eq {ρ : ℕ} (hρ : ρ < c) (u : GL (n ⊕ Fin c) k) (hu : u ∈ N k n c (ρ + 1)) (β : n → k) (t : n) :
    (u * colE c (ρ + 1) β).val (Sum.inl t) (Sum.inr ⟨ρ, hρ⟩) = β t := by sorry
