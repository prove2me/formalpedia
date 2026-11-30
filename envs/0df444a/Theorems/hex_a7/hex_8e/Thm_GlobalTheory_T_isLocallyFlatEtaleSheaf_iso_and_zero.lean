-- Prove2me | Theorems.hex_a7.hex_8e.Thm_GlobalTheory_T_isLocallyFlatEtaleSheaf_iso_and_zero
-- name    : GlobalTheory.T.isLocallyFlatEtaleSheaf_iso_and_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:04.164869+00:00
-- url     : https://prove2.me/theorems/a78e38d1-94c4-4b13-b85a-fb2acdf149f5
-- title:
--   T: is Locally Flat Etale Sheaf iso and zero
-- statement:
--   The T construction uses the is Locally Flat Etale Sheaf iso and zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyFlatEtaleSheafIsoAndZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyFlatEtaleSheafIsoAndZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFlatEtaleSheafIsoAndZero
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFlatEtaleSheafIsoAndZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocallyFlatEtaleSheaf_iso_and_zero : ∀ (R : Type) [CommRing R], (∀ {M N : Shv R}, (M ≅ N) → FlatS M → FlatS N) ∧ ∀ M : Shv R, IsZero M → FlatS M := by sorry
