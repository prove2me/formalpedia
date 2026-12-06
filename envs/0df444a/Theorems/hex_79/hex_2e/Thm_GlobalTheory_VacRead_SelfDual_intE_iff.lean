-- Prove2me | Theorems.hex_79.hex_2e.Thm_GlobalTheory_VacRead_SelfDual_intE_iff
-- name    : GlobalTheory.VacRead.SelfDual.intE_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:48.17149+00:00
-- url     : https://prove2.me/theorems/792e289a-9c7b-5c8b-9f05-b7d2010ab18e
-- title:
--   Self Dual: int E iff
-- statement:
--   The Self Dual construction uses the int E iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L15-L15

import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealExtendConjMulEqAbsNormStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.VacRead.SelfDual.intE_iff {D : Formalism.BasicNotions.D7} {e : D.host.E} : IntE D e ↔ e ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by sorry
