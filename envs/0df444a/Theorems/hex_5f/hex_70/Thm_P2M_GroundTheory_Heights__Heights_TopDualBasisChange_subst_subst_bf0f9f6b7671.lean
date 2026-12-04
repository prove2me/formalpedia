-- Prove2me | Theorems.hex_5f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_subst_subst_bf0f9f6b7671
-- name    : P2M_GroundTheory_Heights__Heights_TopDualBasisChange_subst_subst_bf0f9f6b7671
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:32.768178+00:00
-- url     : https://prove2.me/theorems/5f709701-3375-5da1-b5d6-a18007956abe
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Basis Change subst subst bf0f9f6b7671: P2 M Ground Theory Heights  Heights Top Dual Basis Change subst subst bf0f9f6b7671
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Basis Change subst subst bf0f9f6b7671 construction uses the P2 M Ground Theory Heights  Heights Top Dual Basis Change subst subst bf0f9f6b7671 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L26-L45

import Mathlib
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualBasisChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_TopDualBasisChange_subst_subst_bf0f9f6b7671 {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (f : MRing (dualBlocks T)) :
    intCoordSubst A (intCoordSubst B f) = f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualBasisChange».«subst_subst» := P2M_GroundTheory_Heights__Heights_TopDualBasisChange_subst_subst_bf0f9f6b7671
