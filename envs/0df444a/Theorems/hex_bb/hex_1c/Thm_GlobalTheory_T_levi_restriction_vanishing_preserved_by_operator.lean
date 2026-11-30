-- Prove2me | Theorems.hex_bb.hex_1c.Thm_GlobalTheory_T_levi_restriction_vanishing_preserved_by_operator
-- name    : GlobalTheory.T.levi_restriction_vanishing_preserved_by_operator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:07:49.58913+00:00
-- url     : https://prove2.me/theorems/bb1c8372-0254-5780-b0c5-58aa7254070b
-- title:
--   T: levi restriction vanishing preserved by operator
-- statement:
--   The T construction uses the levi restriction vanishing preserved by operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviRestrictionVanishingPreservedByOperatorStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviRestrictionVanishingPreservedByOperatorStatement.lean#L8-L9

import Mathlib
import Definitions.hex_16.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRestrictionVanishingPreservedByOperator
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_af.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRestrictionVanishingPreservedByOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_restriction_vanishing_preserved_by_operator : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (hr : r ≤ a) (f : Sm E a), (∀ (m₁ : GA E r) (m₂ : GA E (a - r)), f.1 (GlobalTheory.LeviGA.blkGL hr (m₁, m₂)) = 0) → ∀ (τ : E →+* ℂ) (i j : Fin a), ((i : ℕ) < r ↔ (j : ℕ) < r) → ∀ (m₁ : GA E r) (m₂ : GA E (a - r)), (Eop τ i j f).1 (GlobalTheory.LeviGA.blkGL hr (m₁, m₂)) = 0 := by sorry
