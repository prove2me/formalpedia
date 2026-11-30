-- Prove2me | Theorems.hex_97.hex_cb.Thm_ReciprocityTheory_PGsh_Up_mem_pP
-- name    : ReciprocityTheory.PGsh.Up.mem_pP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T17:23:09.957045+00:00
-- url     : https://prove2.me/theorems/97cbddef-d8a4-5691-9a8b-b3e2f920d619
-- title:
--   Up: mem p P
-- statement:
--   The Up construction uses the mem p P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MulVecMemPP.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MulVecMemPP.lean#L24-L31

import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_DualLattices_MulVecMemPP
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
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}
omit [Fact p.Prime]

theorem ReciprocityTheory.PGsh.Up.mem_pP {n : ℕ} (w : Fin n → R) :
    w ∈ Ideal.span {(p : R)} • (⊤ : Submodule R (Fin n → R)) ↔ ∃ w', w = (p : R) • w' := by sorry
