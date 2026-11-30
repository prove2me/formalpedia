-- Prove2me | Theorems.hex_7d.hex_1e.Thm_LevelTowerAlt_N1_cast_sum
-- name    : LevelTowerAlt.N1.cast_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:10:33.032136+00:00
-- url     : https://prove2.me/theorems/7d1ea43d-e2bf-5805-b3de-b3aeeafab290
-- title:
--   N1: cast sum
-- statement:
--   The N1 construction uses the cast sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsUnitOfSum.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsUnitOfSum.lean#L40-L44

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem LevelTowerAlt.N1.cast_sum {r' : ℕ} (e : r' = r) {b₀ b : Fin r → V} {T : Matrix (Fin r) (Fin r) Ω}
    (h : ∀ k, b k = ∑ k', T k' k • b₀ k') (k : Fin r') :
    (b ∘ Fin.cast e) k = ∑ k', (T.submatrix (Fin.cast e) (Fin.cast e)) k' k • (b₀ ∘ Fin.cast e) k' := by sorry
