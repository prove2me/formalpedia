-- Prove2me | Theorems.hex_6e.hex_20.Thm_GlobalTheory_AdelicLattice_card_quot_eq_of_dense
-- name    : GlobalTheory.AdelicLattice.card_quot_eq_of_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:57:48.088486+00:00
-- url     : https://prove2.me/theorems/6e20728d-14af-54db-97a5-5ec85f117f9e
-- title:
--   Adelic Lattice: card quot eq of dense
-- statement:
--   The Adelic Lattice construction uses the card quot eq of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L63-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L63-L109

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice

theorem GlobalTheory.AdelicLattice.card_quot_eq_of_dense {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (ψ : R →+* S) (ι : M →+ N) (hι : ∀ a x, ι (a • x) = ψ a • ι x) (p : ℕ)
    (𝔞 : Ideal R) (𝔟 : Ideal S) (hpa : (p : R) ∈ 𝔞) (hab : ∀ a ∈ 𝔞, ψ a ∈ 𝔟)
    (hba : ∀ s ∈ 𝔟, ∃ a ∈ 𝔞, ∃ t : S, s = ψ a + (p : S) * t)
    (hd : ∀ y : N, ∃ (x : M) (z : N), y = ι x + (p : S) • z)
    (hi : ∀ (x : M) (z : N), ι x = (p : S) • z → ∃ u : M, x = (p : R) • u) :
    Nat.card (N ⧸ (𝔟 • ⊤ : Submodule S N)) = Nat.card (M ⧸ (𝔞 • ⊤ : Submodule R M)) := by sorry
