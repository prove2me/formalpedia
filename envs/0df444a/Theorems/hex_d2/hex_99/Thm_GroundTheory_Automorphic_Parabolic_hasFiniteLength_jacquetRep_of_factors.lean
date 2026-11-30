-- Prove2me | Theorems.hex_d2.hex_99.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep_of_factors
-- name    : GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep_of_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:06.705969+00:00
-- url     : https://prove2.me/theorems/d299903c-72fd-5788-a103-0d096499c36a
-- title:
--   Parabolic: has Finite Length jacquet Rep of factors
-- statement:
--   The Parabolic construction uses the has Finite Length jacquet Rep of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L230-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L230-L267

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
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
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}

theorem GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep_of_factors (hπ : IsSmooth π) (hfl : HasFiniteLength π)
    (β : Fin n → ℕ)
    (H : ∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (GL (Fin n) F) V')
      [π'.IsIrreducible], IsSmooth π' → IsSubquotient π' π → HasFiniteLength (jacquetRep F n β π')) :
    HasFiniteLength (jacquetRep F n β π) := by sorry
