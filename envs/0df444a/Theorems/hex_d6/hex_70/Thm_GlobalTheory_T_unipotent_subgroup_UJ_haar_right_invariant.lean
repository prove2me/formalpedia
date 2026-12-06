-- Prove2me | Theorems.hex_d6.hex_70.Thm_GlobalTheory_T_unipotent_subgroup_UJ_haar_right_invariant
-- name    : GlobalTheory.T.unipotent_subgroup_UJ_haar_right_invariant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:38:45.43489+00:00
-- url     : https://prove2.me/theorems/d6706529-164b-5444-9847-f0e17046f819
-- title:
--   T: unipotent subgroup UJ haar right invariant
-- statement:
--   The T construction uses the unipotent subgroup UJ haar right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentSubgroupUJHaarRightInvariantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariant
import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_subgroup_UJ_haar_right_invariant : ∀ {n : ℕ} (ε : Fin n → Bool) (m : ℕ) (S : Subgroup (Formalism.REAL.UJ ε)), IsClosed (S : Set (Formalism.REAL.UJ ε)) → (∀ g ∈ S, (Formalism.MainNotions.S.uMat g - 1) ^ m = 0) → ∀ μ : Measure (Formalism.REAL.UJ ε), Formalism.L2.SG.RealObj.IsHaarLoc (S : Set (Formalism.REAL.UJ ε)) μ → ∀ s ∈ S, μ.map (fun x => x * s) = μ := by sorry
