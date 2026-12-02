-- Prove2me | Theorems.hex_85.hex_a4.Thm_Formalism_IndefR_Fin_U1_bE_one
-- name    : Formalism.IndefR.Fin.U1.bE_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:50.833921+00:00
-- url     : https://prove2.me/theorems/85a4d3b4-d0ca-55bb-bfdb-aa1468aa977d
-- title:
--   U1: b E one
-- statement:
--   The U1 construction uses the b E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LinIndepOneDelta.lean#L71-L72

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

theorem Formalism.IndefR.Fin.U1.bE_one : bE σ δ hδ hδ0 h2 1 = δ := by sorry
