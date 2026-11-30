-- Prove2me | Theorems.hex_7d.hex_69.Thm_Formalism_IndefR_Fin_U1_mkE_mul
-- name    : Formalism.IndefR.Fin.U1.mkE_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:23.184064+00:00
-- url     : https://prove2.me/theorems/7d6991e3-5fb3-5499-9799-d4d6641ec179
-- title:
--   U1: mk E mul
-- statement:
--   The U1 construction uses the mk E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L119-L125

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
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
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (Δ : F) (hΔ : algebraMap F E Δ = δ * δ)
variable (R : Type) [CommRing R] [Algebra F R]
include hΔ

theorem Formalism.IndefR.Fin.U1.mkE_mul (a b a' b' : R) :
    mkE (F := F) δ R a b * mkE (F := F) δ R a' b' =
      mkE (F := F) δ R (a * a' + algebraMap F R Δ * (b * b')) (a * b' + b * a') := by sorry
