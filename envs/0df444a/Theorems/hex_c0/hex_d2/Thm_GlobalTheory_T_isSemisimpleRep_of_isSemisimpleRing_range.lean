-- Prove2me | Theorems.hex_c0.hex_d2.Thm_GlobalTheory_T_isSemisimpleRep_of_isSemisimpleRing_range
-- name    : GlobalTheory.T.isSemisimpleRep_of_isSemisimpleRing_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:33:08.476965+00:00
-- url     : https://prove2.me/theorems/c0d24452-b83e-423f-a584-52d4a663e155
-- title:
--   T: is Semisimple Rep of is Semisimple Ring range
-- statement:
--   The T construction uses the is Semisimple Rep of is Semisimple Ring range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemisimpleRepOfIsSemisimpleRingRangeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemisimpleRepOfIsSemisimpleRingRangeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemisimpleRepOfIsSemisimpleRingRange
import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ea.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemisimpleRepOfIsSemisimpleRingRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSemisimpleRep_of_isSemisimpleRing_range : ∀ (Γ k : Type) [Group Γ] [Field k] (d : ℕ) (ρ : MonoidAlgebra k Γ →ₐ[k] Matrix (Fin d) (Fin d) k), IsSemisimpleRing ρ.range → IsSSRep ((ρ.toMonoidHom.comp (MonoidAlgebra.of k Γ)).toHomUnits) := by sorry
