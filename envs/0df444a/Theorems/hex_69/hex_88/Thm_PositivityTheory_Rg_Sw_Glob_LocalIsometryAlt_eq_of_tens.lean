-- Prove2me | Theorems.hex_69.hex_88.Thm_PositivityTheory_Rg_Sw_Glob_LocalIsometryAlt_eq_of_tens
-- name    : PositivityTheory.Rg.Sw.Glob.LocalIsometryAlt.eq_of_tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:43:41.386743+00:00
-- url     : https://prove2.me/theorems/69880733-8aff-5883-a0eb-a716246099aa
-- title:
--   Local Isometry Alt: eq of tens
-- statement:
--   The Local Isometry Alt construction uses the eq of tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocalL2Isometry.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocalL2Isometry.lean#L19-L26

import Definitions.hex_76.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenOps
import Definitions.hex_cf.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlanchLoc
import Definitions.hex_8d.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Planch
import Definitions.hex_8a.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2Isometry
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocalIsometryAlt
variable {D : D7}

theorem PositivityTheory.Rg.Sw.Glob.LocalIsometryAlt.eq_of_tens {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {m n : ℕ} {fr : Matrix (Fin m) (Fin m) ℂ}
    (hfr : IsUnit fr.det) {Ψ : Mx D m n → ℂ} (hΨ : AwayCls θ τ fr Ψ) {x₀ : Mx D m n} (hx₀ : Ψ x₀ ≠ 0)
    {g₁ g₂ : (Fin m → Fin n → ℂ) → ℂ} (h : tens θ τ fr g₁ Ψ = tens θ τ fr g₂ Ψ) : g₁ = g₂ := by sorry
