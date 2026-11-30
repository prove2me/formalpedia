-- Prove2me | Theorems.hex_cf.hex_a5.Thm_GlobalTheory_LeviDeriv_block_infGL
-- name    : GlobalTheory.LeviDeriv.block_infGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:09.543247+00:00
-- url     : https://prove2.me/theorems/cfa542a4-fc74-5791-ad8f-1c506dd16983
-- title:
--   Levi Deriv: block inf GL
-- statement:
--   The Levi Deriv construction uses the block inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviRestrictionVanishingPreservedByOperator.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviRestrictionVanishingPreservedByOperator.lean#L28-L39

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_16.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRestrictionVanishingPreservedByOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.LeviDeriv.block_infGL (y : GL (Fin a) (Cinf E))
    (hy : ∀ i j : Fin a, ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ (y : Matrix (Fin a) (Fin a) (Cinf E)) i j = 0) :
    ∀ i j : Fin a, ((i : ℕ) < r ↔ (j : ℕ) < r) ∨ (infGL E a y : Matrix (Fin a) (Fin a) (Ad E)) i j = 0 := by sorry
