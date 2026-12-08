-- Prove2me | Theorems.hex_c1.hex_01.Thm_CovariantLearning_theorem_4
-- name    : CovariantLearning.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:15.371485+00:00
-- url     : https://prove2.me/theorems/c101aa7b-e580-5d89-8afc-20cb445f9660
-- title:
--   Theorem 4 — the Fig. 1 circuit implements the random purification channel ρ^{⊗n} ↦ Ω_{G,n}(ρ) for finite G
-- statement:
--   **Theorem 4** (random purification channel of G-invariant states), arXiv:2609.39280v1, p. 15. For a finite group `G`, the circuit of Fig. 1 (plus state, `ctrl-R`, `QFT_{Wr_n}`, discarding the Fourier index, `τ_{Ū_α}` and `Ū_Sch†`) maps `ρ^{⊗n}` to `Ω_{G,n}(ρ)` for every `ρ ∈ S_G(H)`. The circuit is written for every complete system of irreducible matrices `η_ξ` of `Wr_n` and every generalized Schur transform adapted to the same matrices.
--
--   Differences from the source:
--   - generalization: the circuit uses the fixed induced little-group matrices γ_α of Eq. (75) in QFT_{Wr_n} and the generalized Schur transform built from them → the identity is stated for every complete system of irreducible matrices η of Wr_n and every Schur transform adapted to the same matrices; reason: the paper's choice is one such consistent pair; the proof uses only Schur orthogonality and the consistency
--   - encoding: Fig. 1/2: τ_{Ū_α} prepared conditioned on α, Fourier index j discarded → the label is dephased before preparing τ, and the padded index j is traced (indices compared as integers); reason: the state is block diagonal in α at that point (Eq. (85)), so coherent and incoherent conditioning give the same output
--   - encoding: tensor factors ordered as written → the n-fold space has basis Fin n → ι; E^{⊗n} ⊗ H^{⊗n} (resp. E^{⊗n} ⊗ O^{⊗n}) ordering of Ω_{G,n}; reason: reordering of tensor factors; Eq. (79) groups E^{⊗n} ⊗ H^{⊗n}
--   - encoding: the normalized Haar measure on U_G(H) (resp. on W_G) → the (chosen) probability measure concentrated on the subgroup and invariant under its left translations (resp. its image under the multiplicity isometries); reason: it exists and is unique for compact groups, so it is the Haar measure
-- source:
--   arXiv:2609.39280v1, Theorem 4, p. 15

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 4** (random purification channel of G-invariant states), arXiv:2609.39280v1, p. 15.
For a finite group `G`, the circuit of Fig. 1 (plus state, `ctrl-R`, `QFT_{Wr_n}`, discarding the
Fourier index, `τ_{Ū_α}` and `Ū_Sch†`) maps `ρ^{⊗n}` to `Ω_{G,n}(ρ)` for every `ρ ∈ S_G(H)`. The
circuit is written for every complete system of irreducible matrices `η_ξ` of `Wr_n` and every
generalized Schur transform adapted to the same matrices. -/
theorem theorem_4 {G : Type} [Group G] [Fintype G] [DecidableEq G] {ι : Type} [Fintype ι]
    [DecidableEq ι] (U : G →* UMat ι) (n : ℕ) {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ]
    (dims u : Ξ → ℕ) (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → ι) ℂ) (hη : IsWrIrrepSystem dims η)
    (hS : IsAdaptedSchur (wrRep (rm U) n) dims u η Usch) (ρ : Matrix ι ι ℂ)
    (hρ : ρ ∈ invStates (rm U)) :
    purCircuit (rm U) dims u η Usch (tpow n ρ) = OmegaState (rm U) n ρ := by sorry

end CovariantLearning
