-- Prove2me | Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_fromSpec
-- name    : GlobalTheory.CompanionTheory.ChartAlg.evalAt_fromSpec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:56.132913+00:00
-- url     : https://prove2.me/theorems/51db72ec-576c-5955-8455-49f1f0638ffb
-- title:
--   Chart Alg: eval At from Spec
-- statement:
--   The Chart Alg construction uses the eval At from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L312-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L312-L320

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
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}

theorem GlobalTheory.CompanionTheory.ChartAlg.evalAt_fromSpec (hV : IsAffineOpen V) (h : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V) (a : Γ(X, V)) :
    GlobalTheory.Cris.evalAt (B := Γ(X, V)) hV.fromSpec V h a = a := by sorry
