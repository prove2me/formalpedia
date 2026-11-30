-- Prove2me | Theorems.hex_70.hex_16.Thm_P2M_GlobalTheory_UStab__U_mul_0fd331b41c00
-- name    : P2M_GlobalTheory_UStab__U_mul_0fd331b41c00
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:26.688271+00:00
-- url     : https://prove2.me/theorems/7016818d-96cd-509c-9315-40dd15163e75
-- title:
--   P2 M Global Theory UStab  U mul 0fd331b41c00: P2 M Global Theory UStab  U mul 0fd331b41c00
-- statement:
--   The P2 M Global Theory UStab  U mul 0fd331b41c00 construction uses the P2 M Global Theory UStab  U mul 0fd331b41c00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L72-L74

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
variable {R : Type} [Ring R] (σ : R →+ R)

theorem P2M_GlobalTheory_UStab__U_mul_0fd331b41c00 (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u v : Rˣ) :
    σU σ hm hi (u * v) = σU σ hm hi v * σU σ hm hi u := by sorry

alias «GlobalTheory».«UStab».«σU_mul» := P2M_GlobalTheory_UStab__U_mul_0fd331b41c00
