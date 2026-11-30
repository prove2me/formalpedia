-- Prove2me | Theorems.hex_73.hex_c5.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_away_key
-- name    : GlobalTheory.CompanionTheory.GeoAlgInd.away_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:51.682344+00:00
-- url     : https://prove2.me/theorems/73c5d2b2-24f6-5466-ba0f-76409c3cd177
-- title:
--   Geo Alg Ind: away key
-- statement:
--   The Geo Alg Ind construction uses the away key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L166-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L166-L179

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial

theorem GlobalTheory.CompanionTheory.GeoAlgInd.away_key {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (P : MvPolynomial (Fin d) K) {D : ℕ} (hD : P.totalDegree ≤ D)
    (hf : aeval y (homogP D P) ∈ grK K N (D • e)) :
    HomogeneousLocalization.Away.mk (grK K N) ((mem_homogeneousSubmodule e (y 0)).2 (hy 0)) D
      (aeval y (homogP D P)) hf = eval₂Hom (cst (y 0)) (tau y hy) P := by sorry
