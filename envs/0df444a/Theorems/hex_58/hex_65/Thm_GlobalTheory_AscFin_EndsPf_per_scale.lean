-- Prove2me | Theorems.hex_58.hex_65.Thm_GlobalTheory_AscFin_EndsPf_per_scale
-- name    : GlobalTheory.AscFin.EndsPf.per_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:51:53.744193+00:00
-- url     : https://prove2.me/theorems/58655ed7-64f4-5ed3-a1ce-d0a95b297698
-- title:
--   Ends Pf: per scale
-- statement:
--   The Ends Pf construction uses the per scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardAuxiliaryFramesFitGridEnds.lean#L173-L180

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf

theorem GlobalTheory.AscFin.EndsPf.per_scale {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) {A B : HSp D} {c : ℕ} {ε : D.host.E}
    (a : HermitianOrthogonalExtensionData A B c ε) (dd : BesDat A B a.ι) (hA : GlobalTheory.Unf.CoCpt A) (μ μ' : Measure (GA D A)) (𝓕 𝓕' : Set (GA D A))
    (ν ν' : Measure (NFlag B dd.e)) (𝓝 𝓝' : Set (NFlag B dd.e)) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ A) 𝓕 μ)
    (hμ' : μ'.IsHaarMeasure) (h𝓕' : IsFundamentalDomain (GQ A) 𝓕' μ') (hν : GlobalTheory.Per.IsUnitN B dd.e ν 𝓝)
    (hν' : GlobalTheory.Per.IsUnitN B dd.e ν' 𝓝') (φ : GA D A → ℂ) (F : GA D B → ℂ) (hφ : ∀ γ ∈ GQ A, ∀ g, φ (γ * g) = φ g)
    (hF : ∀ γ ∈ GQ B, ∀ g, F (γ * g) = F g) :
    ∃ r : ℝ, 0 < r ∧ GlobalTheory.Per.besPer ψ dd μ 𝓕 ν 𝓝 (stabilizerEmbedding a) φ F = r * GlobalTheory.Per.besPer ψ dd μ' 𝓕' ν' 𝓝' (stabilizerEmbedding a) φ F := by sorry
