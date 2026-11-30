-- Prove2me | Theorems.hex_bc.hex_cc.Thm_GlobalTheory_DetInv_lead_mul
-- name    : GlobalTheory.DetInv.lead_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:30:51.305011+00:00
-- url     : https://prove2.me/theorems/bccc4a6e-224b-55cb-bd28-25c3ae744f11
-- title:
--   Det Inv: lead mul
-- statement:
--   The Det Inv construction uses the lead mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantElementProduct.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantElementProduct.lean#L8-L17

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_13.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantElementProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.lead_mul {R C : Type} [CommRing R] [Field C] (f : R →+* C) (ξ r r' : R) (n n' : ℕ)
    (c c' : C) (h : Lead f ξ r n c) (h' : Lead f ξ r' n' c') :
    Lead f ξ (r * r') (n + n') (c * c') := by sorry
