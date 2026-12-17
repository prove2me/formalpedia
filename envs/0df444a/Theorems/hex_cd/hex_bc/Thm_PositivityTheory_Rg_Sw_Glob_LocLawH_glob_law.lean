-- Prove2me | Theorems.hex_cd.hex_bc.Thm_PositivityTheory_Rg_Sw_Glob_LocLawH_glob_law
-- name    : PositivityTheory.Rg.Sw.Glob.LocLawH.glob_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:15.790677+00:00
-- url     : https://prove2.me/theorems/cdbc1605-e8f2-5efe-8777-456e0355a213
-- title:
--   Loc Law H: glob law
-- statement:
--   The Loc Law H construction uses the glob law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocLawE.lean#L62-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocLawE.lean#L62-L105

import Definitions.hex_52.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawD
import Definitions.hex_20.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawB
import Definitions.hex_fa.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocLawE
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2d.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absA
import Theorems.hex_db.hex_1b.Thm_Formalism_FourierDecayAlt_P_Mx7_absA
import Theorems.hex_12.hex_5f.Thm_Formalism_L2_Th1_A_Q2_npow
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocLawH
variable {D : D7} {n : ℕ}
set_option maxHeartbeats 400000

theorem PositivityTheory.Rg.Sw.Glob.LocLawH.glob_law {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
    {μ : Measure (Mx D V.rank n)} {ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)} {H : G D n → NNReal}
    {l : D.what₂.Tau → ℝ} {s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {ν : Measure (GA D V)} {τ : D.what₂.Tau}
    {ε : Fin V.rank → Bool} {fr : Matrix (Fin V.rank) (Fin V.rank) ℂ} {ι : PositivityTheory.Rg.Sw.GR n →* G D n}
    (hC : Cx D n V ψ χ θ μ ω H l s ν τ ε fr ι) {L : PositivityTheory.Rg.Sw.GR n → ((Fin V.rank → Fin n → ℂ) → ℂ) → ((Fin V.rank → Fin n → ℂ) → ℂ)}
    (hL : IsLocOp ω l s τ fr ι L) {σ : (D.what₂.Tau → ℂ) →+ AE D} (hσ : GlobalTheory.FockCompare.Chart θ σ) (P : PX V.rank n)
    (y g : PositivityTheory.Rg.Sw.GR n) (hy : (mR y).toBlocks₂₁ = 0) :
    sLd L (cLoc l τ) P (y * g) =
      (χ (Matrix.GeneralLinearGroup.det (unitAt hσ τ (aOf y hy))) : ℂ) *
        npow (absA D (Matrix.GeneralLinearGroup.det (unitAt hσ τ (aOf y hy)))) ((V.rank : ℂ) / 2) *
        sLd L (cLoc l τ) P g := by sorry
