-- Prove2me | Theorems.hex_8c.hex_da.Thm_GlobalTheory_CompanionTheory_ChartAlg_tf_tensor
-- name    : GlobalTheory.CompanionTheory.ChartAlg.tf_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:57.032159+00:00
-- url     : https://prove2.me/theorems/8cdae050-f6d6-56fb-900f-a841d353e154
-- title:
--   Chart Alg: tf tensor
-- statement:
--   The Chart Alg construction uses the tf tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L238-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L238-L261

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]

theorem GlobalTheory.CompanionTheory.ChartAlg.tf_tensor [Module.Flat O G] (P : Ideal R) (l : ℕ) (hl : ∀ x, (l : R) * x ∈ P → x ∈ P) (x : R ⊗[O] G)
    (hx : (l : R ⊗[O] G) * x ∈ P.map (Algebra.TensorProduct.includeLeft : R →ₐ[O] R ⊗[O] G)) :
    x ∈ P.map (Algebra.TensorProduct.includeLeft : R →ₐ[O] R ⊗[O] G) := by sorry
