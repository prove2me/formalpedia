-- Prove2me | Theorems.hex_5e.hex_0a.Thm_Formalism_IndefR_Fin_U1_norm_nat_inf
-- name    : Formalism.IndefR.Fin.U1.norm_nat_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:44.833156+00:00
-- url     : https://prove2.me/theorems/5e0a9ba4-0fab-51d8-bf36-de042d34c3d0
-- title:
--   U1: norm nat inf
-- statement:
--   The U1 construction uses the norm nat inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L18-L20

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

theorem Formalism.IndefR.Fin.U1.norm_nat_inf (w : InfinitePlace F) (m : ℕ) : ‖algebraMap F w.Completion (m : F)‖ = m := by sorry
