-- Prove2me | Theorems.hex_a1.hex_8b.Thm_P2M_PositivityTheory_SiegelWeilFormula_AStep_COneB_fcBd__d8543a450766
-- name    : P2M_PositivityTheory_SiegelWeilFormula_AStep_COneB_fcBd__d8543a450766
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:09.018301+00:00
-- url     : https://prove2.me/theorems/a18bbc05-d8ef-5b4c-9fd6-6a50629867fe
-- title:
--   P2 M Positivity Theory Siegel Weil Formula AStep COne B fc Bd  d8543a450766: P2 M Positivity Theory Siegel Weil Formula AStep COne B fc Bd  d8543a450766
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula AStep COne B fc Bd  d8543a450766 construction uses the P2 M Positivity Theory Siegel Weil Formula AStep COne B fc Bd  d8543a450766 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/AvgHolPf.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/AvgHolPf.lean#L15-L37

import Definitions.hex_cb.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_RatVCocompact
import Definitions.hex_62.hex_66.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_AvgHolPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.AStep.COneB

theorem P2M_PositivityTheory_SiegelWeilFormula_AStep_COneB_fcBd__d8543a450766 (d : SD σ) {nb lam 𝓖} (hc : CoefData (σ := σ) (Y := d.Y) d.b nb lam 𝓖) (T : nF σ d.Y d.b) :
    ∃ K : Set (nA σ d.Y d.b), IsCompact K ∧ ∀ (f : d.G → ℂ) (M : ℝ), (∀ γ ∈ rat2 σ d.Y, ∀ g, f (γ * g) = f g) →
      ∀ y : d.G, (∀ β ∈ K, ‖f (nb β * y)‖ ≤ M) → ‖fc d.B.ψ d.b nb lam 𝓖 f T y‖ ≤ M := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«AStep».«COneB».«fcBd'» := P2M_PositivityTheory_SiegelWeilFormula_AStep_COneB_fcBd__d8543a450766
