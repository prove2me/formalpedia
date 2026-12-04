-- Prove2me | Theorems.hex_b5.hex_9e.Thm_P2M_GlobalTheory_CompanionTheory_DisoHm_IdF_ext__d24f6bca94c2
-- name    : P2M_GlobalTheory_CompanionTheory_DisoHm_IdF_ext__d24f6bca94c2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:03.91705+00:00
-- url     : https://prove2.me/theorems/b59e421c-a8c9-5b53-a845-a60d223110a0
-- title:
--   P2 M Global Theory Companion Theory Diso Hm Id F ext  d24f6bca94c2: P2 M Global Theory Companion Theory Diso Hm Id F ext  d24f6bca94c2
-- statement:
--   The P2 M Global Theory Companion Theory Diso Hm Id F ext  d24f6bca94c2 construction uses the P2 M Global Theory Companion Theory Diso Hm Id F ext  d24f6bca94c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulMPull.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulMPull.lean#L122-L126

import Mathlib
import Definitions.hex_fe.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_LmLeStd
import Definitions.hex_85.hex_cf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem P2M_GlobalTheory_CompanionTheory_DisoHm_IdF_ext__d24f6bca94c2 {a b : IdF A} (h : ∀ T, a.S T = b.S T) : a = b := by sorry

alias «GlobalTheory».«CompanionTheory».«DisoHm».«IdF».«ext'» := P2M_GlobalTheory_CompanionTheory_DisoHm_IdF_ext__d24f6bca94c2
