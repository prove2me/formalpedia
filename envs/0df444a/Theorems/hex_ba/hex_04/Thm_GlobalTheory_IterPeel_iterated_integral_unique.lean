-- Prove2me | Theorems.hex_ba.hex_04.Thm_GlobalTheory_IterPeel_iterated_integral_unique
-- name    : GlobalTheory.IterPeel.iterated_integral_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:21:09.014005+00:00
-- url     : https://prove2.me/theorems/ba040bd3-7dca-5a59-9827-25e2ebe009ac
-- title:
--   Iter Peel: iterated integral unique
-- statement:
--   The Iter Peel construction uses the iterated integral unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarMeasureQuotientGroupProduct.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarMeasureQuotientGroupProduct.lean#L49-L60

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_0a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuotientIntegralOneDoubleCosetEqMulValue
import Definitions.hex_d4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEqSumIndicator
import Definitions.hex_a9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarMeasureQuotientGroupProduct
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
noncomputable section
open GlobalTheory GlobalTheory.IterPeel

theorem GlobalTheory.IterPeel.iterated_integral_unique {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [SecondCountableTopology G₁]
    [LocallyCompactSpace G₁] [T2Space G₁] [MeasurableSpace G₁] [BorelSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] [SecondCountableTopology G₂] [LocallyCompactSpace G₂] [T2Space G₂] [MeasurableSpace G₂]
    [BorelSpace G₂] {R₁ : Subgroup G₁} {R₂ : Subgroup G₂} (hR₁ : IsClosed (R₁ : Set G₁)) (hR₂ : IsClosed (R₂ : Set G₂))
    {ρ₁ : Measure R₁} {μ₁ : Measure G₁} {ρ₂ : Measure R₂} {μ₂ : Measure G₂} [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure]
    [ρ₁.IsHaarMeasure] [ρ₂.IsHaarMeasure] [ρ₁.IsInvInvariant] [ρ₂.IsInvInvariant] {f : G₁ → G₂ → ℂ} {z z' : ℂ}
    (h : Iter2 ρ₁ μ₁ ρ₂ μ₂ f z) (h' : Iter2 ρ₁ μ₁ ρ₂ μ₂ f z') : z = z' := by sorry
