-- Prove2me | Theorems.hex_a3.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep
-- name    : GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:47:57.691592+00:00
-- url     : https://prove2.me/theorems/a3cbd2e3-867d-5352-9f45-8803ec6a7701
-- title:
--   Parabolic: has Finite Length jacquet Rep
-- statement:
--   The Parabolic construction uses the has Finite Length jacquet Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLength.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLength.lean#L120-L124

import Mathlib
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} (hπ : IsSmooth π) (hfl : HasFiniteLength π)
    (β : Fin n → ℕ) : HasFiniteLength (jacquetRep F n β π) := by sorry
