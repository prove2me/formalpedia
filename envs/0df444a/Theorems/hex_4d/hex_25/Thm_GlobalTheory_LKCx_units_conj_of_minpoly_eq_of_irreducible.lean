-- Prove2me | Theorems.hex_4d.hex_25.Thm_GlobalTheory_LKCx_units_conj_of_minpoly_eq_of_irreducible
-- name    : GlobalTheory.LKCx.units_conj_of_minpoly_eq_of_irreducible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:28.238376+00:00
-- url     : https://prove2.me/theorems/4d25f37a-87da-52ab-94b4-2c1a479cfa39
-- title:
--   LKCx: units conj of minpoly eq of irreducible
-- statement:
--   The LKCx construction uses the units conj of minpoly eq of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkolemNoetherConjugacy.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkolemNoetherConjugacy.lean#L10-L23

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitConjOfMinpolyEq
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_d8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx

theorem GlobalTheory.LKCx.units_conj_of_minpoly_eq_of_irreducible : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (a b : G.Cˣ),
    minpoly G.F (a : G.C) = minpoly G.F (b : G.C) → Irreducible (minpoly G.F (b : G.C)) →
      ∃ g : G.Cˣ, (a : G.C) = g * b * ↑g⁻¹ := by sorry
