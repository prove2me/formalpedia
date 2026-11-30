-- Prove2me | Theorems.hex_5f.hex_ef.Thm_Formalism_IndefR_Fin_U1_weakApprox
-- name    : Formalism.IndefR.Fin.U1.weakApprox
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:48.526842+00:00
-- url     : https://prove2.me/theorems/5fef9816-63aa-5853-8ff3-44c85d16aab2
-- title:
--   U1: weak Approx
-- statement:
--   The U1 construction uses the weak Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L181-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L181-L312

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.weakApprox (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ∀ w : InfinitePlace F, w.Completion)
    (s : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (ηi : InfinitePlace F → ℝ) (hηi : ∀ w, 0 < ηi w) (ηf : HeightOneSpectrum (𝓞 F) → ℝ) (hηf : ∀ v, 0 < ηf v) :
    ∃ c : F, (∀ w, ‖algebraMap F w.Completion c - t w‖ < ηi w) ∧
      ∀ v ∈ S, ‖algebraMap F (v.adicCompletion F) c - s v‖ < ηf v := by sorry
