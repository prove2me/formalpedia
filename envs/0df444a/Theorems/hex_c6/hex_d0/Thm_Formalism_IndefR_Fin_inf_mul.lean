-- Prove2me | Theorems.hex_c6.hex_d0.Thm_Formalism_IndefR_Fin_inf_mul
-- name    : Formalism.IndefR.Fin.inf_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:22:52.342586+00:00
-- url     : https://prove2.me/theorems/c6d0c6b9-d71b-5541-8c50-f0840a7919e3
-- title:
--   Fin: inf mul
-- statement:
--   The Fin construction uses the inf mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteIdempotentMulEq.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteIdempotentMulEq.lean#L21-L32

import Definitions.hex_66.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatAnn
import Definitions.hex_cb.hex_44.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteIdempotentMulEq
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fin.inf_mul (z : AE D) :
    algebraMap (AF D.host.F) (AE D) (pairA D.host.F 1 0) * z = incInf D (infPart D z) := by sorry
