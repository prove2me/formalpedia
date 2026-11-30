-- Prove2me | Theorems.hex_88.hex_fd.Thm_GlobalTheory_FinGL_Mir_finrank_eig_exchange
-- name    : GlobalTheory.FinGL.Mir.finrank_eig_exchange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:58.340137+00:00
-- url     : https://prove2.me/theorems/88fde36f-4e0d-5c2f-97a3-da6c0f0803a3
-- title:
--   Mir: finrank eig exchange
-- statement:
--   The Mir construction uses the finrank eig exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L145-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L145-L185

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

theorem GlobalTheory.FinGL.Mir.finrank_eig_exchange [FiniteDimensional ℂ V] [Finite G] [Fintype F] (τ : Representation ℂ G V) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) (D K K' : Subgroup G) (f l m : G → F) (hf : ∀ x ∈ D, ∀ y ∈ D, f (x * y) = f x + f y + l x * m y)
    (hl : ∀ x ∈ D, ∀ y ∈ D, l (x * y) = l x + l y) (hm : ∀ x ∈ D, ∀ y ∈ D, m (x * y) = m x + m y)
    (hK : ∀ x, x ∈ K ↔ x ∈ D ∧ m x = 0) (hK' : ∀ x, x ∈ K' ↔ x ∈ D ∧ l x = 0)
    (hs : ∀ t, ∃ x ∈ K, l x = t) (hs' : ∀ t, ∃ x ∈ K', m x = t) :
    finrank ℂ (eig τ K fun g => ψ (f g)) = finrank ℂ (eig τ K' fun g => ψ (f g)) := by sorry
