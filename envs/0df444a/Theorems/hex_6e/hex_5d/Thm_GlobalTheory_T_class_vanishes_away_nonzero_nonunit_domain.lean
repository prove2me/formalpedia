-- Prove2me | Theorems.hex_6e.hex_5d.Thm_GlobalTheory_T_class_vanishes_away_nonzero_nonunit_domain
-- name    : GlobalTheory.T.class_vanishes_away_nonzero_nonunit_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:20.050608+00:00
-- url     : https://prove2.me/theorems/6e5d80f6-e6ef-5a3e-823a-b6c2eff9ac15
-- title:
--   T: class vanishes away nonzero nonunit domain
-- statement:
--   The T construction uses the class vanishes away nonzero nonunit domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomainStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomainStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_40.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.class_vanishes_away_nonzero_nonunit_domain : ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B], ¬ IsField B → IsUnit (q : B) → ∀ (n i : ℤ) (x : Ht q (sp B) n i), pull _ (spMap (algebraMap B (FractionRing B))) _ _ x = 0 → ∃ f : B, f ≠ 0 ∧ ¬ IsUnit f ∧ pull _ (spMap (algebraMap B (Localization.Away f))) _ _ x = 0 := by sorry
