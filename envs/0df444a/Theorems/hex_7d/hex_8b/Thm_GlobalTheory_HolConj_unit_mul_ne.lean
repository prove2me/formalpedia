-- Prove2me | Theorems.hex_7d.hex_8b.Thm_GlobalTheory_HolConj_unit_mul_ne
-- name    : GlobalTheory.HolConj.unit_mul_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:25:51.858122+00:00
-- url     : https://prove2.me/theorems/7d8bb9bc-964a-5a93-b31d-1e4769f8817b
-- title:
--   Hol Conj: unit mul ne
-- statement:
--   The Hol Conj construction uses the unit mul ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFamilyConjConstant.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFamilyConjConstant.lean#L31-L33

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory
open GlobalTheory.HolConj
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem GlobalTheory.HolConj.unit_mul_ne (j : J) (p q p' r : Fin (d j)) (h : q ≠ p') :
    unit (d := d) j p q * unit j p' r = 0 := by sorry
