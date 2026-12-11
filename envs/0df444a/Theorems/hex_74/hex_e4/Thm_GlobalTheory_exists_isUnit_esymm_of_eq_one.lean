-- Prove2me | Theorems.hex_74.hex_e4.Thm_GlobalTheory_exists_isUnit_esymm_of_eq_one
-- name    : GlobalTheory.exists_isUnit_esymm_of_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:11:38.186777+00:00
-- url     : https://prove2.me/theorems/74e48ecd-ac86-5241-b7c0-3f66f860e835
-- title:
--   Global Theory: exists is Unit esymm of eq one
-- statement:
--   The Global Theory construction uses the exists is Unit esymm of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingElementarySymmetricUnit.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingElementarySymmetricUnit.lean#L10-L42

import Mathlib
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingElementarySymmetricUnit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZM
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_isUnit_esymm_of_eq_one :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (A : Type) [Fintype A] (y : A → R) (a₀ : A),
      y a₀ = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card A ∧
        IsUnit ((Finset.univ.val.map y).esymm k) := by sorry
