-- Prove2me | Theorems.hex_4f.hex_40.Thm_Formalism_IndefR_Fin_U1_re_mk
-- name    : Formalism.IndefR.Fin.U1.re_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:54.641491+00:00
-- url     : https://prove2.me/theorems/4f406862-8ab4-54a8-901f-5d21a37f1bf0
-- title:
--   U1: re mk
-- statement:
--   The U1 construction uses the re mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L87-L89

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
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
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]
variable (σ : E →ₐ[F] E) (δ : E) (hδ : σ δ = -δ) (hδ0 : δ ≠ 0) (h2 : Module.finrank F E = 2)
variable (R : Type) [CommRing R] [Algebra F R]

theorem Formalism.IndefR.Fin.U1.re_mk (a b : R) : cP σ δ hδ hδ0 h2 R (mkE δ R a b) = a := by sorry
