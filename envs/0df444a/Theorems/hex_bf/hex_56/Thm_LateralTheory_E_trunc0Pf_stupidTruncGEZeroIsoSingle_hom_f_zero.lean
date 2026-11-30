-- Prove2me | Theorems.hex_bf.hex_56.Thm_LateralTheory_E_trunc0Pf_stupidTruncGEZeroIsoSingle_hom_f_zero
-- name    : LateralTheory.E.trunc0Pf.stupidTruncGEZeroIsoSingle_hom_f_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:28.071132+00:00
-- url     : https://prove2.me/theorems/bf56f941-1ae9-50f2-98f6-6b98f91ac6f0
-- title:
--   trunc0 Pf: stupid Trunc GEZero Iso Single hom f zero
-- statement:
--   The trunc0 Pf construction uses the stupid Trunc GEZero Iso Single hom f zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L39-L42

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

theorem LateralTheory.E.trunc0Pf.stupidTruncGEZeroIsoSingle_hom_f_zero (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] :
    (eIso K).hom.f 0 = (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE 0) (i := 0) (by simp)).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X 0)).inv := by sorry
