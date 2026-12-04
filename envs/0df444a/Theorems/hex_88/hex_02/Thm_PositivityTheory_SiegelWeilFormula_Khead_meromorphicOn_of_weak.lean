-- Prove2me | Theorems.hex_88.hex_02.Thm_PositivityTheory_SiegelWeilFormula_Khead_meromorphicOn_of_weak
-- name    : PositivityTheory.SiegelWeilFormula.Khead.meromorphicOn_of_weak
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:22.241411+00:00
-- url     : https://prove2.me/theorems/8802f521-a7b6-5745-b80d-b7cd7b438dac
-- title:
--   Khead: meromorphic On of weak
-- statement:
--   The Khead construction uses the meromorphic On of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/MeromorphicOnOfWeak.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/MeromorphicOnOfWeak.lean#L24-L37

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_f5.hex_a1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_MeromorphicOnOfWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.SiegelWeilFormula
open GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Khead.meromorphicOn_of_weak {Ê : ℂ → G2 σ Y → ℂ}
    (hw : ∀ s₀, ∃ (k : ℕ) (U : Set ℂ) (H : ℂ → modFun σ Y), U ∈ 𝓝 s₀ ∧
      (∀ s ∈ U, s ≠ s₀ → ∀ x, (H s).1 x = (s - s₀) ^ k * Ê s x) ∧
      ∀ μ, IsGrowForm μ → DifferentiableOn ℂ (fun s => μ (H s)) U) (x : G2 σ Y) :
    MeromorphicOn (Ê · x) Set.univ := by sorry
