-- Prove2me | Theorems.hex_7b.hex_e6.Thm_GlobalTheory_Glue_EvRing_ev_ring
-- name    : GlobalTheory.Glue.EvRing.ev_ring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:56:38.559535+00:00
-- url     : https://prove2.me/theorems/7be6adc5-7a39-5960-85aa-53062d843388
-- title:
--   Ev Ring: ev ring
-- statement:
--   The Ev Ring construction uses the ev ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvOfFintype.lean#L75-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvOfFintype.lean#L75-L166

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
open GlobalTheory.K5.Basic

theorem GlobalTheory.Glue.EvRing.ev_ring : ∀ (p : ℕ) [Fact p.Prime], ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ (T : GlobalTheory.K5.Tower p Ω) (n : ℕ), ∀ (ψ : O0 p →+* Ω), IsReb T n ψ →
    (∀ (C D : HahnSeries ℤ Ω) (x x' y y' : Ω), Ev ψ C.coeff x x' → Ev ψ D.coeff y y' →
      Ev ψ (C * D).coeff (x * y) (x' * y + x * y') ∧ Ev ψ (C + D).coeff (x + y) (x' + y') ∧
      Ev ψ (C - D).coeff (x - y) (x' - y')) ∧
    (∀ (c : ℤ → Ω) (x x' : Ω), Ev ψ c x x' → IsInt p x ∧ IsInt p x' ∧ (∃ C : HahnSeries ℤ Ω, C.coeff = c) ∧
      (∃ x'', Ev ψ (fun r => (r : Ω) * c r) x' x'') ∧
      (∀ e : Ω, IsInt p e → IsAlgZp p e → Ev ψ (fun r => e * c r) (e * x) (e * x')) ∧
      ∀ g : Gal p Ω, g (T.qq n) = T.qq n → Ev ψ (fun r => g (c r)) (g x) (g x')) := by sorry
