-- Prove2me | Theorems.hex_cb.hex_f9.Thm_Formalism_IndefR_Fin_U1_exists_good_int
-- name    : Formalism.IndefR.Fin.U1.exists_good_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:42.996976+00:00
-- url     : https://prove2.me/theorems/cbf923ff-4bbc-50cd-a1da-1693ff83270d
-- title:
--   U1: exists good int
-- statement:
--   The U1 construction uses the exists good int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L39-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L39-L58

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.exists_good_int (Δ : F) (hΔ : Δ ≠ 0) : ∃ N0 : ℕ, N0 ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 F),
    ‖(N0 : v.adicCompletion F)‖ = 1 →
      ‖(2 : v.adicCompletion F)‖ = 1 ∧ ‖algebraMap F (v.adicCompletion F) Δ‖ = 1 := by sorry
