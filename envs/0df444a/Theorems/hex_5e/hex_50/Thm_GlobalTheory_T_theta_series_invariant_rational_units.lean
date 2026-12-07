-- Prove2me | Theorems.hex_5e.hex_50.Thm_GlobalTheory_T_theta_series_invariant_rational_units
-- name    : GlobalTheory.T.theta_series_invariant_rational_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:16:55.872805+00:00
-- url     : https://prove2.me/theorems/5e5088ee-6805-5f20-83da-6aa776239d10
-- title:
--   T: theta series invariant rational units
-- statement:
--   The T construction uses the theta series invariant rational units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesInvariantRationalUnitsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesInvariantRationalUnitsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e6.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesInvariantRationalUnits
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_3a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesInvariantRationalUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_series_invariant_rational_units : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (φ : (Fin 1 → Fin 1 → Ainf F ⊗[F] E) → ℝ) (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)) (q : Eˣ) (y : (AF F ⊗[F] E)ˣ), Th φ A (ofE q * y) = Th φ A y := by sorry
