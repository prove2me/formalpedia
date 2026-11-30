-- Prove2me | Theorems.hex_b0.hex_37.Thm_GlobalTheory_T_kStable_submodule_eq_top_of_highestWeight_le
-- name    : GlobalTheory.T.kStable_submodule_eq_top_of_highestWeight_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:45:55.974795+00:00
-- url     : https://prove2.me/theorems/b03724f8-ece4-58cd-bae8-4f7e13db1852
-- title:
--   T: k Stable submodule eq top of highest Weight le
-- statement:
--   The T construction uses the k Stable submodule eq top of highest Weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KStableSubmoduleEqTopOfHighestWeightLeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KStableSubmoduleEqTopOfHighestWeightLeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KStableSubmoduleEqTopOfHighestWeightLe
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_87.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KStableSubmoduleEqTopOfHighestWeightLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kStable_submodule_eq_top_of_highestWeight_le : ∀ (p q : ℕ) (M : GKMod p q) (N : Submodule ℂ M.V), KStable M.act N → (∀ μ, hwSub M.act μ ≤ N) → N = ⊤ := by sorry
