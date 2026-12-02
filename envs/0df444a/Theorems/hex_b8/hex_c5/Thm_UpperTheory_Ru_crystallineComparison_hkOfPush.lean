-- Prove2me | Theorems.hex_b8.hex_c5.Thm_UpperTheory_Ru_crystallineComparison_hkOfPush
-- name    : UpperTheory.Ru.crystallineComparison.hkOfPush
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:50.021568+00:00
-- url     : https://prove2.me/theorems/b8c5cd46-1316-5a36-825f-31fc30cc6da6
-- title:
--   crystalline Comparison: hk Of Push
-- statement:
--   The crystalline Comparison construction uses the hk Of Push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/DescIsoOfPb.lean#L88-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/DescIsoOfPb.lean#L88-L114

import Definitions.hex_b5.hex_ed.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_HkOfPush
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_ff.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_DescIsoOfPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem UpperTheory.Ru.crystallineComparison.hkOfPush : UpperTheory.Ru.crystallineComparison.HkOfPush := by sorry
