-- Prove2me | Theorems.hex_a2.hex_6c.Thm_UpperTheory_fourier_injective_schwartz_bruhat
-- name    : UpperTheory.fourier_injective_schwartz_bruhat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:32.442497+00:00
-- url     : https://prove2.me/theorems/a26cf742-26b9-516c-8f9d-980c6b8c31aa
-- title:
--   Upper Theory: fourier injective schwartz bruhat
-- statement:
--   The Upper Theory construction uses the fourier injective schwartz bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierInjectiveSchwartzBruhat.lean#L134-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FourierInjectiveSchwartzBruhat.lean#L134-L170

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_40.hex_b6.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierInjectiveSchwartzBruhat
import Theorems.hex_10.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_four

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.fourier_injective_schwartz_bruhat :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
        ∀ [MeasurableSpace (Fv F v ⊗[F] E)] [BorelSpace (Fv F v ⊗[F] E)] (m : Measure (Fv F v ⊗[F] E)) [m.IsAddHaarMeasure], ∀ T ∈ SB (Fv F v ⊗[F] E), (∀ t, four v ψ m T t = 0) → T = 0 := by sorry
