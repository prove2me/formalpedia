-- Prove2me | Theorems.hex_aa.hex_35.Thm_Formalism_IndefR_Fin_U1_compB_inf
-- name    : Formalism.IndefR.Fin.U1.compB_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:41.40622+00:00
-- url     : https://prove2.me/theorems/aa355990-a641-545a-8c72-942d4c954e4c
-- title:
--   U1: comp B inf
-- statement:
--   The U1 construction uses the comp B inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L94-L96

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

theorem Formalism.IndefR.Fin.U1.compB_inf (P R : F) (a b : AF F) (w : InfinitePlace F) :
    (a * -algebraMap F (AF F) R + b * algebraMap F (AF F) P).1 w =
      a.1 w * -algebraMap F w.Completion R + b.1 w * algebraMap F w.Completion P := by sorry
