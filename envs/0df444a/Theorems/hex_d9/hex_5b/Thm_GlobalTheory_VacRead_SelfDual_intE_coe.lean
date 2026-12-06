-- Prove2me | Theorems.hex_d9.hex_5b.Thm_GlobalTheory_VacRead_SelfDual_intE_coe
-- name    : GlobalTheory.VacRead.SelfDual.intE_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:42.03884+00:00
-- url     : https://prove2.me/theorems/d95bb9a5-cd78-501d-bee1-c54c0334d624
-- title:
--   Self Dual: int E coe
-- statement:
--   The Self Dual construction uses the int E coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L40-L40

import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealExtendConjMulEqAbsNormStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDual
import Theorems.hex_b2.hex_47.Thm_GlobalTheory_NbVec_intE_coe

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

theorem GlobalTheory.VacRead.SelfDual.intE_coe (D : Formalism.BasicNotions.D7) (c : 𝓞 D.host.E) : IntE D (c : D.host.E) := by sorry
