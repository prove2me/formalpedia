-- Prove2me | Theorems.hex_ba.hex_cc.Thm_GlobalTheory_NormSum_reps_and_stabilisers
-- name    : GlobalTheory.NormSum.reps_and_stabilisers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:14.161481+00:00
-- url     : https://prove2.me/theorems/baccb25a-8d64-5069-a7a3-fd9a17ee89db
-- title:
--   Norm Sum: reps and stabilisers
-- statement:
--   The Norm Sum construction uses the reps and stabilisers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsSmallSpherical.lean#L186-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsSmallSpherical.lean#L186-L199

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPairSpherical
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.NormSum

theorem GlobalTheory.NormSum.reps_and_stabilisers {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) (p : ℕ)
    [hp : Fact p.Prime] :
    (∀ q : Cls D P.d P.J, ∃ h, DoubleCoset.mk (ratG D P.d) P.J h = q ∧ IntegralOver D p h) ∧
      ∀ h, gam D P.J h ≠ 0 ∧ padicValNat p (gam D P.J h) ≤
        padicValNat p (8 ^ (2 * fF D * P.d) * (2 * (2 * fF D * P.d)).factorial) := by sorry
