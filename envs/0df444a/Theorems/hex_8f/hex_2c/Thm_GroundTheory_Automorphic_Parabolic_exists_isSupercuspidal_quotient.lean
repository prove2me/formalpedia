-- Prove2me | Theorems.hex_8f.hex_2c.Thm_GroundTheory_Automorphic_Parabolic_exists_isSupercuspidal_quotient
-- name    : GroundTheory.Automorphic.Parabolic.exists_isSupercuspidal_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:51.618636+00:00
-- url     : https://prove2.me/theorems/8f2ced2f-9dd0-5731-97ab-2a51c5af8536
-- title:
--   Parabolic: exists is Supercuspidal quotient
-- statement:
--   The Parabolic construction uses the exists is Supercuspidal quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L241-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L241-L287

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}

theorem GroundTheory.Automorphic.Parabolic.exists_isSupercuspidal_quotient {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (GL (Fin m) F) U} (hτ : IsSmooth τ)
    (hτc : ∀ ε : Fin m → ℕ, (∃ k l, ε k ≠ ε l) → Subsingleton (JacquetModule F m ε τ))
    {u₀ : U} (hu₀ : u₀ ≠ 0) :
    ∃ (A : Subrepresentation τ) (Y : Submodule ℂ A.toSubmodule)
      (hY : ∀ g, Y ≤ Y.comap (A.toRepresentation g)),
      (Representation.quotient A.toRepresentation Y hY).IsIrreducible ∧
      IsSmooth (Representation.quotient A.toRepresentation Y hY) ∧
      IsSupercuspidal (Representation.quotient A.toRepresentation Y hY) := by sorry
