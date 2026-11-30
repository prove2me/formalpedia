-- Prove2me | Theorems.hex_c6.hex_44.Thm_GlobalTheory_T_compact_conj_charpoly_bounded_denominators_awayP
-- name    : GlobalTheory.T.compact_conj_charpoly_bounded_denominators_awayP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:59.141241+00:00
-- url     : https://prove2.me/theorems/c644e1ed-c68b-5ae7-90fb-df058c977448
-- title:
--   T: compact conj charpoly bounded denominators away P
-- statement:
--   The T construction uses the compact conj charpoly bounded denominators away P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactConjCharpolyBoundedDenominatorsAwayPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactConjCharpolyBoundedDenominatorsAwayPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayP
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_46.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_conj_charpoly_bounded_denominators_awayP : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Ω : Set G.GAf), IsCompact Ω → ∃ D : ℕ, 0 < D ∧ ∀ (g : G.GAf) (y : G.C) (x : (AfP p ⊗[ℚ] G.C)ˣ), g ∈ Ω → (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : AfP p ⊗[ℚ] G.C) = (x : AfP p ⊗[ℚ] G.C) * inC G (AfP p) y * ((x⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)) → ∀ i, ∃ k : ℕ, ∃ a : ℤ, ((D * p ^ k : ℕ) : ℚ) * (LinearMap.mulLeft ℚ y).charpoly.coeff i = a := by sorry
