-- Prove2me | Theorems.hex_c9.hex_a5.Thm_GlobalTheory_T_chains_iso_of_free_iso
-- name    : GlobalTheory.T.chains_iso_of_free_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:03.740462+00:00
-- url     : https://prove2.me/theorems/c9a5ee8e-d61d-5175-9c4c-74ce2035ef61
-- title:
--   T: chains iso of free iso
-- statement:
--   The T construction uses the chains iso of free iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsoOfFreeIsoStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsoOfFreeIsoStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIso
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem GlobalTheory.T.chains_iso_of_free_iso : ∀ (R : Type) [CommRing R] {E E' : Spc} (f : E ⟶ E'), (∀ n, IsIso ((free R).map (f.app n))) → IsIso ((chains R).map f) := by sorry
