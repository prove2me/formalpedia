-- Prove2me | Theorems.hex_6f.hex_cb.Thm_GlobalTheory_EtC_classVanishesAway
-- name    : GlobalTheory.EtC.classVanishesAway
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:58.309948+00:00
-- url     : https://prove2.me/theorems/6fcb9b4a-7f31-57d2-a31a-74d712d588d8
-- title:
--   Et C: class Vanishes Away
-- statement:
--   The Et C construction uses the class Vanishes Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomain.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomain.lean#L115-L137

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
open GlobalTheory.EtC.FracAway

theorem GlobalTheory.EtC.classVanishesAway : ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B], ¬ IsField B → IsUnit (q : B) →
    ∀ (n i : ℤ) (x : Ht q (sp B) n i), pull _ (spMap (algebraMap B (FractionRing B))) _ _ x = 0 →
    ∃ f : B, f ≠ 0 ∧ ¬ IsUnit f ∧ pull _ (spMap (algebraMap B (Localization.Away f))) _ _ x = 0 := by sorry
