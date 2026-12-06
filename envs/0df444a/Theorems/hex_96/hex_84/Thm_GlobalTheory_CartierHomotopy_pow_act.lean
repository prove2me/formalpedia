-- Prove2me | Theorems.hex_96.hex_84.Thm_GlobalTheory_CartierHomotopy_pow_act
-- name    : GlobalTheory.CartierHomotopy.pow_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:27:29.137189+00:00
-- url     : https://prove2.me/theorems/96844b1a-d0ac-5cd5-b592-dd1273336ee5
-- title:
--   Cartier Homotopy: pow act
-- statement:
--   The Cartier Homotopy construction uses the pow act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierProjectionProperties.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierProjectionProperties.lean#L21-L28

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]

theorem GlobalTheory.CartierHomotopy.pow_act (A : AddMonoid.End (abelian₂ K)) (B : AddMonoid.End K) (w : abelian₂ K)
    (h : ∀ c, A (c • w) = B c • w) (k : ℕ) (c : K) : (A ^ k) (c • w) = (B ^ k) c • w := by sorry
