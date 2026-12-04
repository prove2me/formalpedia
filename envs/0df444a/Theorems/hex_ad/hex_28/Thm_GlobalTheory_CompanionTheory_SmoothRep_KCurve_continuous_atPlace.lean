-- Prove2me | Theorems.hex_ad.hex_28.Thm_GlobalTheory_CompanionTheory_SmoothRep_KCurve_continuous_atPlace
-- name    : GlobalTheory.CompanionTheory.SmoothRep.KCurve.continuous_atPlace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:10:51.597257+00:00
-- url     : https://prove2.me/theorems/ad28d7a0-8036-5a72-8044-ae18e3195ae7
-- title:
--   KCurve: continuous at Place
-- statement:
--   The KCurve construction uses the continuous at Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExponentialPathExists.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExponentialPathExists.lean#L48-L50

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_89.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExponentialPathExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep GlobalTheory.CompanionTheory.SmoothRep.KCurve
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.SmoothRep.KCurve.continuous_atPlace (w : InfinitePlace E) :
    Continuous (atPlace (a := a) w) := by sorry
