-- Prove2me | Theorems.hex_5b.hex_9f.Thm_GlobalTheory_AwayPDen_charpoly_den_bounded
-- name    : GlobalTheory.AwayPDen.charpoly_den_bounded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:27.33815+00:00
-- url     : https://prove2.me/theorems/5b9fbe4c-c9f4-5234-bf6a-69ddc6d451c6
-- title:
--   Away PDen: charpoly den bounded
-- statement:
--   The Away PDen construction uses the charpoly den bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactConjCharpolyBoundedDenominatorsAwayP.lean#L23-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactConjCharpolyBoundedDenominatorsAwayP.lean#L23-L56

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyTensorLeftMulConjOneTmulStatement
import Definitions.hex_39.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdeleStatement
import Definitions.hex_f7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAwayStatement
import Definitions.hex_fd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AwayPDen

theorem GlobalTheory.AwayPDen.charpoly_den_bounded : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Ω : Set G.GAf), IsCompact Ω → ∃ D : ℕ, 0 < D ∧ ∀ (g : G.GAf) (y : G.C) (x : (AfP p ⊗[ℚ] G.C)ˣ), g ∈ Ω → (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : AfP p ⊗[ℚ] G.C) = (x : AfP p ⊗[ℚ] G.C) * inC G (AfP p) y * ((x⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)) → ∀ i, ∃ k : ℕ, ∃ a : ℤ, ((D * p ^ k : ℕ) : ℚ) * (LinearMap.mulLeft ℚ y).charpoly.coeff i = a := by sorry
