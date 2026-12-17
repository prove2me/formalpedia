-- Prove2me | Theorems.hex_4d.hex_12.Thm_OracleDistill_lemma_11
-- name    : OracleDistill.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:28.537615+00:00
-- url     : https://prove2.me/theorems/4d1209b3-5d19-59fb-8209-81ebffb170d6
-- title:
--   Lemma 11 — branch vectors: orthogonal, binomial norms, eigenvectors of the response counts
-- statement:
--   (Branch decomposition; arXiv:2609.31596v1, Lemma 11, p. 39). The branch vectors `{|B_h⟩}_{h ∈ {0,1}^L}` of Eq. (B30) satisfy: 1. they are mutually orthogonal; 2. their squared norms are `‖|B_h⟩‖₂² = η^{|h|}(1 − η)^{L−|h|}`; 3. for every response bit `j`, each branch vector is an eigenvector of the response count `W_j` of Eq. (B20), `W_j|B_h⟩ = W_j(h)|B_h⟩`, `W_j(h) = |{l ∈ [L] : h_l = 1, τ_{lj} ⊕ f(x)_j = 1}|` (B31). The seed is a unit vector and `η = |⟨0^n|Θ_s⟩|²`.
--
--   Differences from the source:
--   - generalization: matched component √η|x⟩ (Eq. (B13)) → matched component ⟨x|Θ(x)⟩|x⟩ = Θ_s(0^n)|x⟩; reason: covers seeds whose amplitude at 0^n has a phase; equals √η|x⟩ for the paper's seeds (nonnegative amplitude, Eq. (21)); norms and the three properties are unchanged
--   - encoding: branch vectors and the response count W_j → branchVec on the stage 2 space (QI × DI) × (QR × DR); W_j = respCountOp j = ∑_l Π^{(l,j)}_R; the seed is a unit vector; reason: Lean register layout; same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 11, p. 39

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 11** (Branch decomposition; arXiv:2609.31596v1, Lemma 11, p. 39). The branch vectors
`{|B_h⟩}_{h ∈ {0,1}^L}` of Eq. (B30) satisfy: 1. they are mutually orthogonal; 2. their squared norms
are `‖|B_h⟩‖₂² = η^{|h|}(1 − η)^{L−|h|}`; 3. for every response bit `j`, each branch vector is an
eigenvector of the response count `W_j` of Eq. (B20), `W_j|B_h⟩ = W_j(h)|B_h⟩`,
`W_j(h) = |{l ∈ [L] : h_l = 1, τ_{lj} ⊕ f(x)_j = 1}|` (B31).

The seed is a unit vector and `η = |⟨0^n|Θ_s⟩|²`. -/
theorem lemma_11 {n m L : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m)
    (x : Bits n) (y : Bits m) (τ : Fin L → Bits m) :
    (∀ h h' : Fin L → Bool, h ≠ h' →
      ip (branchVec Θs f x y τ h) (branchVec Θs f x y τ h') = 0) ∧
    (∀ h : Fin L → Bool, vnorm (branchVec Θs f x y τ h) ^ 2 =
      matchedPower Θs ^ weight h * (1 - matchedPower Θs) ^ (L - weight h)) ∧
    (∀ (j : Fin m) (h : Fin L → Bool), respCountOp j *ᵥ branchVec Θs f x y τ h =
      (branchCount f x τ h j : ℂ) • branchVec Θs f x y τ h) := by sorry

end OracleDistill
