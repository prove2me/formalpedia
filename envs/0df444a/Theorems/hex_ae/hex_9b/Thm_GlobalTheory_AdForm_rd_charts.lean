-- Prove2me | Theorems.hex_ae.hex_9b.Thm_GlobalTheory_AdForm_rd_charts
-- name    : GlobalTheory.AdForm.rd_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:58:20.241482+00:00
-- url     : https://prove2.me/theorems/ae9b36e5-2637-50fa-ad71-30f54efa8eb8
-- title:
--   Ad Form: rd charts
-- statement:
--   The Ad Form construction uses the rd charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalarFormsOnChartsOfTrueColumnTuple.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalarFormsOnChartsOfTrueColumnTuple.lean#L26-L70

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFinGL
import Definitions.hex_24.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTuple
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
open GlobalTheory.AdForm.ChartVal

theorem GlobalTheory.AdForm.rd_charts : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (Ch : ℕ → Type) (A : TwDat I l Z u a Ch), A.Is → ∀ θ, IsInfFam θ → ∀ (i : ℕ) (hi : i ≤ B.R.m), ∀ φ ∈ (I.fm l u a).Fi i, (∀ c, (fun z : FrN (I.rec7 l Z) (B.R.N i) => φ c ⟨z.1, z.2⟩) ∈ ValC _ (Formalism.L2.Forms.lamT (D := (I.rec7 l Z)) u i)) ∧ ∀ β y, ∀ γ ∈ GQ ((I.rec7 l Z).sp.X i), ∀ c, ∀ k ∈ GinfC ((I.rec7 l Z).sp.X i), ∀ (κ : A.U i β) (y' : (I.chain l u a).Y i), IsTr (G := fun _ => 1) (infM θ _ (rankN (I.rec7 l Z) i hi) k) ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ → A.rd θ i hi β φ y (γ * (A.h i β c * k) * κ.1) = (A.chi i β κ : ℂ) * φ c.1 y' := by sorry
