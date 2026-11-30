-- Prove2me | Theorems.hex_71.hex_19.Thm_GlobalTheory_FinGL_Transport_triMap_apply
-- name    : GlobalTheory.FinGL.Transport.triMap_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:37:08.050579+00:00
-- url     : https://prove2.me/theorems/71198e94-e60e-5a77-93f8-d44ddda71f2c
-- title:
--   Transport: tri Map apply
-- statement:
--   The Transport construction uses the tri Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L67-L69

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

theorem GlobalTheory.FinGL.Transport.triMap_apply (e : κ' →+* κ) (b : Fin r → ℕ) (p : blockTri (κ := κ') b) (i j : Fin r) :
    ((triMap e b p : GL (Fin r) κ) : Matrix (Fin r) (Fin r) κ) i j =
      e (((p : GL (Fin r) κ') : Matrix (Fin r) (Fin r) κ') i j) := by sorry
