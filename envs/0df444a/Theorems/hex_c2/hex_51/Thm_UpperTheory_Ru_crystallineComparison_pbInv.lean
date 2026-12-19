-- Prove2me | Theorems.hex_c2.hex_51.Thm_UpperTheory_Ru_crystallineComparison_pbInv
-- name    : UpperTheory.Ru.crystallineComparison.pbInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:14:00.674993+00:00
-- url     : https://prove2.me/theorems/c2515ca2-b0eb-58e2-b3f3-e82300a2b806
-- title:
--   crystalline Comparison: pb Inv
-- statement:
--   The crystalline Comparison construction uses the pb Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PullbackFinRelation.lean#L356-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PullbackFinRelation.lean#L356-L358

import Definitions.hex_54.hex_42.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GalAwayCongr
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_e9.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackFinRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison GroundTheory.PAdicHodge

theorem UpperTheory.Ru.crystallineComparison.pbInv :
    ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (B₀ : PB l K) (r : Res l K), InvC B₀ r := by sorry
