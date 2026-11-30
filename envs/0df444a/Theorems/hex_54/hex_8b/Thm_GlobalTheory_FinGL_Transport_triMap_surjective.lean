-- Prove2me | Theorems.hex_54.hex_8b.Thm_GlobalTheory_FinGL_Transport_triMap_surjective
-- name    : GlobalTheory.FinGL.Transport.triMap_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:37:06.598197+00:00
-- url     : https://prove2.me/theorems/548b62d4-d1be-54d1-a5a6-9c7d9fb2d7ad
-- title:
--   Transport: tri Map surjective
-- statement:
--   The Transport construction uses the tri Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L71-L74

import Mathlib
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Transport
open Formalism.L2.DIV
variable {κ κ' : Type} [Field κ] [Field κ'] {r : ℕ}

theorem GlobalTheory.FinGL.Transport.triMap_surjective (e : κ' ≃+* κ) (b : Fin r → ℕ) : Function.Surjective (triMap (e : κ' →+* κ) b) := by sorry
