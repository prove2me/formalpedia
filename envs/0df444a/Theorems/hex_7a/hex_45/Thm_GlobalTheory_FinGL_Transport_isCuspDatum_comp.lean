-- Prove2me | Theorems.hex_7a.hex_45.Thm_GlobalTheory_FinGL_Transport_isCuspDatum_comp
-- name    : GlobalTheory.FinGL.Transport.isCuspDatum_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:29.809015+00:00
-- url     : https://prove2.me/theorems/7a4541aa-f53b-555e-bdc9-ea67e5b63407
-- title:
--   Transport: is Cusp Datum comp
-- statement:
--   The Transport construction uses the is Cusp Datum comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspProdCharTransport.lean#L83-L91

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

theorem GlobalTheory.FinGL.Transport.isCuspDatum_comp {V : Type} [AddCommGroup V] [Module ℂ V] (e : κ' ≃+* κ) (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := κ) b) V) (h : IsCuspDatum b σ) :
    IsCuspDatum b (σ.comp (triMap (e : κ' →+* κ) b) : Representation ℂ (blockTri (κ := κ') b) V) := by sorry
