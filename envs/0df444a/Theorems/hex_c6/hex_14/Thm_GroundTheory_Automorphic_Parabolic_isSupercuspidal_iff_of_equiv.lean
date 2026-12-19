-- Prove2me | Theorems.hex_c6.hex_14.Thm_GroundTheory_Automorphic_Parabolic_isSupercuspidal_iff_of_equiv
-- name    : GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:32:47.450517+00:00
-- url     : https://prove2.me/theorems/c61447e8-2b8b-5cce-bf88-7897b9b85177
-- title:
--   Parabolic: is Supercuspidal iff of equiv
-- statement:
--   The Parabolic construction uses the is Supercuspidal iff of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean#L34-L35

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin n) F) V} {π' : Representation ℂ (GL (Fin n) F) V'}

theorem GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_of_equiv (e : π.Equiv π') : IsSupercuspidal π ↔ IsSupercuspidal π' := by sorry
