-- Prove2me | Theorems.hex_c0.hex_bd.Thm_CrystallineSemistableComparison_Pb_split_field
-- name    : CrystallineSemistableComparison.Pb.split_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:43.465269+00:00
-- url     : https://prove2.me/theorems/c0bd8744-4b97-50b9-8335-bb9e23699f3e
-- title:
--   Pb: split field
-- statement:
--   The Pb construction uses the split field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SplittingFieldLattices/SplitField.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SplittingFieldLattices/SplitField.lean#L24-L25

import Mathlib
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensTransportSymm
import Definitions.hex_6b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PdPBotPos
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Definitions.hex_f3.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgPullSqC
import Definitions.hex_70.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparison
import Definitions.hex_eb.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltration
import Definitions.hex_22.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingTensorFiltration
import Definitions.hex_86.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverField
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.split_field : ∀ {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) (m : ℕ),
    pdP γ m = ⊥ → Nonempty (GrSplit K γ m) := by sorry
