-- Prove2me | Theorems.hex_48.hex_cd.Thm_GlobalTheory_FinGL_Mir_finrank_eig_half
-- name    : GlobalTheory.FinGL.Mir.finrank_eig_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:00.660127+00:00
-- url     : https://prove2.me/theorems/48cd9a39-7354-53dd-9187-952248a50b3e
-- title:
--   Mir: finrank eig half
-- statement:
--   The Mir construction uses the finrank eig half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L127-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L127-L143

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V F : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Field F]

theorem GlobalTheory.FinGL.Mir.finrank_eig_half [FiniteDimensional ℂ V] [Finite G] [Fintype F] (τ : Representation ℂ G V) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) (K C : Subgroup G) (f l : G → F) (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y)
    (hl : ∀ x ∈ K, ∀ y ∈ K, l (x * y) = l x + l y) (hs : ∀ t, ∃ x ∈ K, l x = t) (hC : ∀ x, x ∈ C ↔ x ∈ K ∧ l x = 0)
    (hy : ∀ t, ∃ y : G, ∀ u ∈ K, y⁻¹ * u * y ∈ K ∧ l (y⁻¹ * u * y) = l u ∧ f (y⁻¹ * u * y) = f u + t * l u) :
    finrank ℂ (eig τ C fun g => ψ (f g)) = Fintype.card F * finrank ℂ (eig τ K fun g => ψ (f g)) := by sorry
