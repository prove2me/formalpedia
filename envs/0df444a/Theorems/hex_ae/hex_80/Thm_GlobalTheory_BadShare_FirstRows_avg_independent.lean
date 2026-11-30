-- Prove2me | Theorems.hex_ae.hex_80.Thm_GlobalTheory_BadShare_FirstRows_avg_independent
-- name    : GlobalTheory.BadShare.FirstRows.avg_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:59.293819+00:00
-- url     : https://prove2.me/theorems/ae806059-7fa8-44a0-8259-74a88e935830
-- title:
--   First Rows: avg independent
-- statement:
--   The First Rows construction uses the avg independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankGeOfGenericFreeRowsFirst.lean#L181-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankGeOfGenericFreeRowsFirst.lean#L181-L235

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.FirstRows
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M)

theorem GlobalTheory.BadShare.FirstRows.avg_independent [FiniteDimensional ℂ M] {L : Lev g N} (hL : L.sharp = false) {x : M} (hx0 : x ≠ 0)
    (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x) {k : ℕ} (hk : k < N) (R : Finset (GG g N))
    (hR : ∀ w ∈ R, InBlock k w ∧ ∃ σ : Equiv.Perm (Fin N), ∀ a b, w.val a b ≠ 0 → a = σ b)
    (hχ : ∀ w ∈ R, ∀ u u' : GG g N, IsUp g N u → IsUp g N u' → InBlock k u → InBlock k u' →
      u * w = w * u' → L.chi u = L.chi u') :
    LinearIndependent ℂ fun w : R => avg ρ L k x w := by sorry
