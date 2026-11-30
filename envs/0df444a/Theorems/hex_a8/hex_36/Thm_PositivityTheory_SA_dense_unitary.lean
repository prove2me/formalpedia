-- Prove2me | Theorems.hex_a8.hex_36.Thm_PositivityTheory_SA_dense_unitary
-- name    : PositivityTheory.SA.dense_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:35:17.762281+00:00
-- url     : https://prove2.me/theorems/a836b3a6-3f2d-508a-935b-b24153b0fee4
-- title:
--   SA: dense unitary
-- statement:
--   The SA construction uses the dense unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L42-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L42-L102

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology

theorem PositivityTheory.SA.dense_unitary {K R : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsArtinianRing R] [Nontrivial R] (ι : K →+* R) (hd : DenseRange ι) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (cσ : Continuous σ) (hu : ∀ x : R, IsUnit x → (∀ᶠ y in 𝓝 x, IsUnit y) ∧ ContinuousAt Ring.inverse x) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (hG : (G.map c)ᵀ = G) (hdet : G.det ≠ 0) (g : Matrix (Fin n) (Fin n) R)
    (hg : gᵀ * G.map ι * g.map σ = G.map ι) :
    g ∈ closure {M | ∃ γ : Matrix (Fin n) (Fin n) K, γᵀ * G * γ.map c = G ∧ M = γ.map ι} := by sorry
