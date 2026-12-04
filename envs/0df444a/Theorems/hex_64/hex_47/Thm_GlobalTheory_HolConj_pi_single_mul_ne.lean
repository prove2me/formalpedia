-- Prove2me | Theorems.hex_64.hex_47.Thm_GlobalTheory_HolConj_pi_single_mul_ne
-- name    : GlobalTheory.HolConj.pi_single_mul_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:28:44.623479+00:00
-- url     : https://prove2.me/theorems/64477612-5aa6-55ab-938d-92071a0ce88d
-- title:
--   Hol Conj: pi single mul ne
-- statement:
--   The Hol Conj construction uses the pi single mul ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFamilyConjConstant.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFamilyConjConstant.lean#L16-L21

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

theorem GlobalTheory.HolConj.pi_single_mul_ne {R : J → Type} [∀ i, MulZeroClass (R i)] {i j : J} (h : i ≠ j)
    (x : R i) (y : R j) : (Pi.single i x : Π k, R k) * Pi.single j y = 0 := by sorry
