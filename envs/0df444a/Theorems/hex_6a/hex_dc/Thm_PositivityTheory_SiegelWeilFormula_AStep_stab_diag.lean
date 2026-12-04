-- Prove2me | Theorems.hex_6a.hex_dc.Thm_PositivityTheory_SiegelWeilFormula_AStep_stab_diag
-- name    : PositivityTheory.SiegelWeilFormula.AStep.stab_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:17:28.568948+00:00
-- url     : https://prove2.me/theorems/6adcaeae-761f-51d1-a0e4-0740a05e325a
-- title:
--   AStep: stab diag
-- statement:
--   The AStep construction uses the stab diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/WeightFactorDilation.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/WeightFactorDilation.lean#L13-L22

import Definitions.hex_2d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_CharacterW1TraceExp
import Definitions.hex_03.hex_3a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_WeightFactorDilation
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

theorem PositivityTheory.SiegelWeilFormula.AStep.stab_diag {n : ℕ} (i₀ : Fin n) (dv : Fin n → ℂ) (hdv : ∀ k, k ≠ i₀ → dv k = 1)
    (β : Matrix (Fin n) (Fin n) ℂ) (hr : ∀ l, β i₀ l = 0) (hc : ∀ k, β k i₀ = 0) :
    (Matrix.diagonal dv)ᴴ * β * Matrix.diagonal dv = β := by sorry
