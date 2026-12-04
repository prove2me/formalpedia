-- Prove2me | Theorems.hex_4c.hex_11.Thm_GlobalTheory_FunObj_hasConductor_psiAt_AA
-- name    : GlobalTheory.FunObj.hasConductor_psiAt_AA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:01:17.671701+00:00
-- url     : https://prove2.me/theorems/4c114601-66d7-5ab6-87c3-bac6aa831424
-- title:
--   Fun Obj: has Conductor psi At AA
-- statement:
--   The Fun Obj construction uses the has Conductor psi At AA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemValuationEq.lean#L59-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemValuationEq.lean#L59-L130

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Theorems.hex_0f.hex_df.Thm_GlobalTheory_FunObj_Good_atPl_mul
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_FunObj_Good_char_int
import Theorems.hex_61.hex_5b.Thm_GlobalTheory_FunObj_Good_cpt_pair
import Theorems.hex_c8.hex_ca.Thm_GlobalTheory_FunObj_Good_exists_pole
import Theorems.hex_81.hex_03.Thm_GlobalTheory_FunObj_Good_inc_mul_inc
import Theorems.hex_9b.hex_1f.Thm_GlobalTheory_FunObj_Good_isEquiv_Kw
import Theorems.hex_4b.hex_c9.Thm_GlobalTheory_FunObj_Good_mem_Dinv
import Theorems.hex_93.hex_15.Thm_GlobalTheory_FunObj_Good_mem_intAE
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_FunObj_Good_psiAt_eq_one
import Theorems.hex_3d.hex_f0.Thm_GlobalTheory_FunObj_Good_trace_inc_pair
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_FunObj_Good_valued_alg
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1e.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_xi
import Theorems.hex_82.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_xi_mem_Dinv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi)
open GlobalTheory.FunObj.Good (char_int mem_Dinv atPl_mul inc_mul_inc mem_intAE exists_pole isEquiv_Kw valued_alg psiAt_eq_one
  trace_inc_pair cpt_pair)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
open CondAA

theorem GlobalTheory.FunObj.hasConductor_psiAt_AA {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (w : Pl D.host.E) :
    HasConductor (psiAt W w) (genAt w D.host.AA * genAt w D.host.AAbar) := by sorry
