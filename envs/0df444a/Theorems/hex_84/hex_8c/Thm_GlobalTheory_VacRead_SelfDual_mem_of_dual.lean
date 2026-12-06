-- Prove2me | Theorems.hex_84.hex_8c.Thm_GlobalTheory_VacRead_SelfDual_mem_of_dual
-- name    : GlobalTheory.VacRead.SelfDual.mem_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:50.513468+00:00
-- url     : https://prove2.me/theorems/848cf8d1-85a6-508b-8c6f-08f970b100ea
-- title:
--   Self Dual: mem of dual
-- statement:
--   The Self Dual construction uses the mem of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L92-L105

import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealExtendConjMulEqAbsNormStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_36.hex_de.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_mem_of_dual
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_PlaceModel_mem_of_dual
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Pointwise
open GlobalTheory GlobalTheory.VacRead GlobalTheory.VacRead.SelfDual
open GlobalTheory.InertSign (IntE hE)

theorem GlobalTheory.VacRead.SelfDual.mem_of_dual (D : Formalism.BasicNotions.D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E)
    (hn : (Ideal.absNorm cc : D.host.E) ≠ 0) (hs : GlobalTheory.NormExact.IsScale D cc r) {y : D.host.E}
    (hy : ∀ x ∈ bInv D cc r, IntE D (y * D.host.conj x)) : y ∈ bInv D cc r := by sorry
