-- Prove2me | Theorems.hex_68.hex_47.Thm_GlobalTheory_CompanionTheory_NewtonSlope_first_slope
-- name    : GlobalTheory.CompanionTheory.NewtonSlope.first_slope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:51.930782+00:00
-- url     : https://prove2.me/theorems/684793ca-cae4-5e4c-b01d-d559018984d0
-- title:
--   Newton Slope: first slope
-- statement:
--   The Newton Slope construction uses the first slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonPolygonSlopeExistence.lean#L46-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonPolygonSlopeExistence.lean#L46-L87

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonSlope

theorem GlobalTheory.CompanionTheory.NewtonSlope.first_slope : ∀ {S : Type} [CommRing S] (ϖ : S), Dich ϖ → Roots ϖ → ∀ (q : ℕ → S) (d M : ℕ),
    0 < d → q d = 1 → q 0 ∣ ϖ ^ M → ∃ c : S, (∀ i, 1 ≤ i → i ≤ d → q 0 ∣ q i * c ^ i) ∧
      ∃ i, 1 ≤ i ∧ i ≤ d ∧ q i * c ^ i ∣ q 0 := by sorry
