-- Prove2me | Theorems.hex_9a.hex_c4.Thm_GlobalTheory_isSSRep_of_isSemisimpleRing_range
-- name    : GlobalTheory.isSSRep_of_isSemisimpleRing_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:17.203693+00:00
-- url     : https://prove2.me/theorems/9ac42016-8176-5fdf-bfa2-6ca4047ef748
-- title:
--   Global Theory: is SSRep of is Semisimple Ring range
-- statement:
--   The Global Theory construction uses the is SSRep of is Semisimple Ring range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemisimpleRepOfIsSemisimpleRingRange.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemisimpleRepOfIsSemisimpleRingRange.lean#L7-L34

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemisimpleRepOfIsSemisimpleRingRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.isSSRep_of_isSemisimpleRing_range :
    ∀ (Γ k : Type) [Group Γ] [Field k] (d : ℕ) (ρ : MonoidAlgebra k Γ →ₐ[k] Matrix (Fin d) (Fin d) k),
      IsSemisimpleRing ρ.range → IsSSRep ((ρ.toMonoidHom.comp (MonoidAlgebra.of k Γ)).toHomUnits) := by sorry
