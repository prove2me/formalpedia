-- Prove2me | Theorems.hex_b4.hex_45.Thm_GlobalTheory_TorFin_mem_invAlg
-- name    : GlobalTheory.TorFin.mem_invAlg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:57:34.343263+00:00
-- url     : https://prove2.me/theorems/b445a502-30a6-5fed-8330-f3a9dfd1f037
-- title:
--   Tor Fin: mem inv Alg
-- statement:
--   The Tor Fin construction uses the mem inv Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNilRad.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNilRad.lean#L54-L57

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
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
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFin.mem_invAlg {A : Type} [Ring A] [Algebra ℂ A] {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A} {T : A} :
    T ∈ invAlg ρ ↔ T ∈ Algebra.adjoin ℂ (Set.range ρ) ∧ ∀ r, ∀ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 →
      (∀ Y, r * ρ Y = ρ (g * Y * g') * r) → r * T = T * r := by sorry
