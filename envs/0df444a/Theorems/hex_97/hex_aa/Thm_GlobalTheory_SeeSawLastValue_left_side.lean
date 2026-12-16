-- Prove2me | Theorems.hex_97.hex_aa.Thm_GlobalTheory_SeeSawLastValue_left_side
-- name    : GlobalTheory.SeeSawLastValue.left_side
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:04:27.358424+00:00
-- url     : https://prove2.me/theorems/97aad4b2-e121-533a-a4ba-f5e08f207626
-- title:
--   See Saw Last Value: left side
-- statement:
--   The See Saw Last Value construction uses the left side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L204-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L204-L247

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_9e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodLinearAndTranslationCombination
import Definitions.hex_17.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFlatMapIndepUnfoldingStep
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_1a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContractionStatement
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedDataEqKernelDataAtLevel
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegralStatement
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_25.hex_bc.Thm_GlobalTheory_RatTrace_left_side
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSawLastValue
open GlobalTheory.SeeSawRhs
variable {D : D7} {c : Comm D} {v : VCom c} {t : Tup c} {w : VTup t}

theorem GlobalTheory.SeeSawLastValue.left_side (hc : c.Is) (hvol : c.VolLast) (hv : v.Is) (ht : t.Is) (hF : VForm v w) (hW : WeilOK (t := t) v)
    (hL : LastLaw D) (hS : SeeLast D) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) (P₁ P₂) (φ : t.Ch j → GA D (c.X j) → ℂ)
    (hφ : ∀ α, IsContAut _ (φ α)) (f : GA D c.T → ℂ) (hf : IsContAut c.T f) :
    t.perF j 0 h φ (liftS (t.om j) (c.vol (j + 1)).μ (c.vol (j + 1)).𝓕
        (liftS (t.omT j h) c.volT.μ c.volT.𝓕 f (t.ptT j h P₂)) (t.pt j P₁)) =
      w.sc j * w.sc (j + 1) * ∑ α, ∑ g ∈ (w.ε j α).support, w.ε j α g * ∫ h' in c.volT.𝓕, rTrans v.bT f h' *
        c.bl j (t.kom j) (t.kom (j + 1)) (φ α) (c.lst j h (v.τ j h) (t.sBF j 0 h)
          (t.om j (g, 1) (comb c.ψ _ _ (w.eQ j) (comb c.ψ _ _ (v.eG j) (v.Ψ j P₁ 1 1))))
          (comb c.ψ _ _ (w.eQT j h) (comb c.ψ _ _ (v.eGT j h) (v.ΨT j h P₂))))
          ((c.oT (j + 1 + 1) h).emb (h', 1)) ∂c.volT.μ := by sorry
