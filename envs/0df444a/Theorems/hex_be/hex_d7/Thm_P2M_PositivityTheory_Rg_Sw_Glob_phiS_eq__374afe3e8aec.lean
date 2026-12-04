-- Prove2me | Theorems.hex_be.hex_d7.Thm_P2M_PositivityTheory_Rg_Sw_Glob_phiS_eq__374afe3e8aec
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_phiS_eq__374afe3e8aec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:09:27.774197+00:00
-- url     : https://prove2.me/theorems/bed753aa-07b3-5e5f-96a4-66d38791b940
-- title:
--   P2 M Positivity Theory Rg Sw Glob phi S eq  374afe3e8aec: P2 M Positivity Theory Rg Sw Glob phi S eq  374afe3e8aec
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob phi S eq  374afe3e8aec construction uses the P2 M Positivity Theory Rg Sw Glob phi S eq  374afe3e8aec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HermSmulOne.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/HermSmulOne.lean#L17-L20

import Definitions.hex_70.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocOpSt
import Definitions.hex_f6.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermSmulOne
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_Glob_phiS_eq__374afe3e8aec {m : ℕ} {θ : InfFam D} {τ : D.what₂.Tau} {fr : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    {Ψ : Mx D m n → ℂ} {P : PX m n} (h : tens θ τ fr (fP c P) Ψ ∈ schwartzA θ m n) : phiS θ τ fr c Ψ P = ⟨_, h⟩ := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«phiS_eq'» := P2M_PositivityTheory_Rg_Sw_Glob_phiS_eq__374afe3e8aec
