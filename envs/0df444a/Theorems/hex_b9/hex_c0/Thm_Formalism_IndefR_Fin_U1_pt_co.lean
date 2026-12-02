-- Prove2me | Theorems.hex_b9.hex_c0.Thm_Formalism_IndefR_Fin_U1_pt_co
-- name    : Formalism.IndefR.Fin.U1.pt_co
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:58.755595+00:00
-- url     : https://prove2.me/theorems/b9c0bbd9-2c1d-4970-8931-e836cef3f1ba
-- title:
--   U1: pt co
-- statement:
--   The U1 construction uses the pt co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ContinuousCoB.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ContinuousCoB.lean#L58-L59

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)

theorem Formalism.IndefR.Fin.U1.pt_co (x : AE D) : pt δ (coA δ hδ hδ0 x) (coB δ hδ hδ0 x) = x := by sorry
