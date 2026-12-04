-- Prove2me | Theorems.hex_be.hex_d6.Thm_P2M_GlobalTheory_Decompl_crd__RW_7bfa59b99520
-- name    : P2M_GlobalTheory_Decompl_crd__RW_7bfa59b99520
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:41:22.73754+00:00
-- url     : https://prove2.me/theorems/bed621e2-8e8f-5e28-9a5c-2bf0ca4c9e8d
-- title:
--   P2 M Global Theory Decompl crd  RW 7bfa59b99520: P2 M Global Theory Decompl crd  RW 7bfa59b99520
-- statement:
--   The P2 M Global Theory Decompl crd  RW 7bfa59b99520 construction uses the P2 M Global Theory Decompl crd  RW 7bfa59b99520 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L186-L188

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Decompl_crd__RW_7bfa59b99520 (LL : FinExt l) (i) (x : RW LL) :
    crd (basisO LL) i (φRW LL x) = frobW l (crd (basisO LL) i x) := by sorry

alias «GlobalTheory».«Decompl».«crd_φRW» := P2M_GlobalTheory_Decompl_crd__RW_7bfa59b99520
