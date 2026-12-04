-- Prove2me | Theorems.hex_ca.hex_0e.Thm_GlobalTheory_T_exists_consecutive_veryAmple_powers_relAmple
-- name    : GlobalTheory.T.exists_consecutive_veryAmple_powers_relAmple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:38:45.87769+00:00
-- url     : https://prove2.me/theorems/ca0e6f35-fa7a-5ecf-a4ed-21948681128e
-- title:
--   T: exists consecutive very Ample powers rel Ample
-- statement:
--   The T construction uses the exists consecutive very Ample powers rel Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConsecutiveVeryAmplePowersRelAmpleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConsecutiveVeryAmplePowersRelAmpleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmple
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_f7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_consecutive_veryAmple_powers_relAmple : ∀ (R : Type) [CommRing R] (X : Over (Spec (CommRingCat.of R))) (L : LB X.left), L.IsLB → RelAmple X L → ∃ d : ℕ, 1 ≤ d ∧ ∀ c : ℕ, c = d ∨ c = d + 1 → ∃ (n : ℕ) (s : Fin (n + 1) → LB.Sec (GlobalTheory.AbLaw.pw L c)), VeryAmpleBy X.hom (GlobalTheory.AbLaw.pw L c) s := by sorry
