-- Prove2me | Theorems.hex_bd.hex_65.Thm_Formalism_L2_DIV_cut_tensorUp
-- name    : Formalism.L2.DIV.cut_tensorUp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:08.932982+00:00
-- url     : https://prove2.me/theorems/bd650f46-725b-5677-8e1f-1a67d509acd0
-- title:
--   DIV: cut tensor Up
-- statement:
--   The DIV construction uses the cut tensor Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L168-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L168-L284

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows
set_option linter.style.haveILetI false

theorem Formalism.L2.DIV.cut_tensorUp {O : Type} [CommRing O] [IsDedekindDomain O] {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (ι : O →+* 𝓞 K) (hι : Function.Injective ι) {φ : O →+* ℂ} (hφ : ∀ a, φ a = σ (ι a))
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : OLat O φ W) (hF : OForm M)
    (e : W →ₗ[ℂ] W) (he : e ∘ₗ e = e) {N : ℕ} (hN : N ≠ 0)
    (hA : ∀ x ∈ M.carrier, (N : ℂ) • e x ∈ M.carrier) (x : W) :
    (∃ (s : Finset W) (c : W → 𝓞 K), (s : Set W) ⊆ M.carrier ∩ Set.range e ∧ x = ∑ y ∈ s, σ (c y) • y) ↔
      ((∃ c : W → 𝓞 K, x = ∑ v ∈ M.gen, σ (c v) • v) ∧ x ∈ Set.range e) := by sorry
