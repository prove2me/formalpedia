-- Prove2me | Theorems.hex_95.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_Afc_fc_levi
-- name    : PositivityTheory.SiegelWeilFormula.Afc.fc_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:07.8005+00:00
-- url     : https://prove2.me/theorems/95f0196a-8174-5804-8b93-c422cf85bad4
-- title:
--   Afc: fc levi
-- statement:
--   The Afc construction uses the fc levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L273-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L273-L349

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Afc.fc_levi (hσ : ∀ a, σ (σ a) = a) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) {ψ : AddChar (AF F) ℂ}
    (hψ : ∀ x : F, ψ (algebraMap F (AF F) x) = 1) {nb : nA σ Y b → G2 σ Y} {lam : Measure (nA σ Y b)}
    {𝓖 : Set (nA σ Y b)} (hc : CoefData (σ := σ) (Y := Y) b nb lam 𝓖) (g : G2 σ Y) (hg : g ∈ rat2 σ Y)
    {A D : Matrix (Fin n) (Fin n) (AE F E)} (hAD : inFrame b g = Matrix.fromBlocks A 0 0 D) (T T₁ : nF σ Y b)
    (hT : (A.map (cA σ))ᵀ * T.1.1 * A = T₁.1.1) (φ : G2 σ Y → ℂ) (hφ : ∀ γ ∈ rat2 σ Y, ∀ x, φ (γ * x) = φ x)
    (x : G2 σ Y) : fc ψ b nb lam 𝓖 φ T (g * x) = fc ψ b nb lam 𝓖 φ T₁ x := by sorry
