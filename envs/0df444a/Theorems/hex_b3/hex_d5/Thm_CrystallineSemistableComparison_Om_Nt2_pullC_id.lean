-- Prove2me | Theorems.hex_b3.hex_d5.Thm_CrystallineSemistableComparison_Om_Nt2_pullC_id
-- name    : CrystallineSemistableComparison.Om.Nt2.pullC_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:38:34.438895+00:00
-- url     : https://prove2.me/theorems/b3d59b68-c57c-5d9e-bfa1-eba9588e6f58
-- title:
--   Nt2: pull C id
-- statement:
--   The Nt2 construction uses the pull C id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/NeedPf.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/NeedPf.lean#L38-L38

import Mathlib
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_CovRefine
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_ff.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CovOfLocal
import Definitions.hex_c1.hex_a1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_NeedPf
import Theorems.hex_4f.hex_f0.Thm_GlobalTheory_CompanionTheory_HodgePull_pullC_id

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2

theorem CrystallineSemistableComparison.Om.Nt2.pullC_id : PullCId := by sorry
