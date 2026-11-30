-- Prove2me | Theorems.hex_d1.hex_68.Thm_GlobalTheory_CompanionTheory_ChartAlg_fromSpec_comp
-- name    : GlobalTheory.CompanionTheory.ChartAlg.fromSpec_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:11.485224+00:00
-- url     : https://prove2.me/theorems/d1685d5c-a592-4426-ba8e-b151c2f2de3e
-- title:
--   Chart Alg: from Spec comp
-- statement:
--   The Chart Alg construction uses the from Spec comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L352-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L352-L363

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

theorem GlobalTheory.CompanionTheory.ChartAlg.fromSpec_comp (q : X ⟶ Spec (CommRingCat.of O)) (hV : IsAffineOpen V) :
    hV.fromSpec ≫ q = Spec.map (CommRingCat.ofHom (strV q V)) := by sorry
