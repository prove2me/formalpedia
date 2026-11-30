-- Prove2me | Theorems.hex_9a.hex_d2.Thm_Formalism_IndefR_Fin_U1_con_inf
-- name    : Formalism.IndefR.Fin.U1.con_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:41.778152+00:00
-- url     : https://prove2.me/theorems/9ad2ab22-0adb-5982-80b7-4b1e5e7d125c
-- title:
--   U1: con inf
-- statement:
--   The U1 construction uses the con inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L60-L62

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

theorem Formalism.IndefR.Fin.U1.con_inf (Δ : F) (a b : AF F) (h : a * a - algebraMap F (AF F) Δ * (b * b) = 1) (w : InfinitePlace F) :
    a.1 w * a.1 w - algebraMap F w.Completion Δ * (b.1 w * b.1 w) = 1 := by sorry
