-- Prove2me | Theorems.hex_6b.hex_fa.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_specMap
-- name    : GlobalTheory.CompanionTheory.ChartAlg.top_le_specMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:37.802896+00:00
-- url     : https://prove2.me/theorems/6bfa9db6-7bbe-5a78-a709-312ce52f398f
-- title:
--   Chart Alg: top le spec Map
-- statement:
--   The Chart Alg construction uses the top le spec Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L324-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L324-L327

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

theorem GlobalTheory.CompanionTheory.ChartAlg.top_le_specMap (hV : IsAffineOpen V) {B : Type} [CommRing B] (g : Γ(X, V) →+* B) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec) ⁻¹ᵁ V := by sorry
