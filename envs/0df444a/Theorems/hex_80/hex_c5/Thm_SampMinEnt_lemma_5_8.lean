-- Prove2me | Theorems.hex_80.hex_c5.Thm_SampMinEnt_lemma_5_8
-- name    : SampMinEnt.lemma_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:15.939681+00:00
-- url     : https://prove2.me/theorems/80c598b4-e78a-5552-9f3a-493b66b1c2f5
-- title:
--   Lemma 5.8, p. 26 — $\min_\alpha H(F|C)_{\rho^\alpha/\sigma}-2\log m\le H(F|C)_{\rho/\sigma}$ for any $F\subseteq ABD$
-- statement:
--   Let $|\Psi_{ABCD}\rangle$ be a vector, $\sigma_C\ge0$ with $\operatorname{supp}\rho_C\subseteq\operatorname{supp}\sigma_C$, $m\ge1$, and $|\Psi^\alpha\rangle$ the split states of Corollary 5.5. For any subsystem $F$ of $ABD$ (a factorization $A\otimes B\otimes D\cong F\otimes G$),
--   $$\min_{\alpha\in[m]}H(F|C)_{\rho^\alpha/\sigma}-2\log m\le H(F|C)_{\rho/\sigma}.$$
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - generalization: F ⊆ ABD an arbitrary subsystem → any bijection e : a × (b × d) ≃ f × g of product bases; reason: every subsystem is such a factorization; the proof (via Lemma B.1) holds for any tensor factorization
--   - generalization: a pure state → any vector; reason: as in Lemma 5.4
--   - encoding: m ∈ ℕ → 1 ≤ m; reason: the minimum over [m] is empty at m = 0
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.8, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.8, p. 26: "Let |Ψ_ABCD⟩, {|Ψ^α_ABCD⟩}_{α∈[m]} and
{Q^α_AD}_{α∈[m]} be as in Corollary 5.5. Let F ⊆ ABD be an arbitrary subsystem. Then
min_{α∈[m]} H(F|C)_{ρ^α/σ} − 2 log m ≤ H(F|C)_{ρ/σ}."
A subsystem `F ⊆ ABD` is a factor of a factorization `e : A ⊗ B ⊗ D ≅ F ⊗ G` of the product basis;
`ρ_FC` traces out `G`.
-/

namespace SampMinEnt

/-- Lemma 5.8 for the split states of Corollary 5.5 and any factorization `ABD = FG`. -/
theorem lemma_5_8 {a b c d f g : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype f] [DecidableEq f]
    [Fintype g] [DecidableEq g] (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ)
    (hσ : σ.PosSemidef) (hsupp : SuppLE (ptraceLeft (ptraceLeft (stateABC Ψ))) σ) (m : ℕ)
    (hm : 1 ≤ m) (e : a × (b × d) ≃ f × g) :
    -- `ρ_FC` of a vector, an operator on `F ⊗ C`
    let ρFC : ((a × (b × c)) × d → ℂ) → Matrix (f × c) (f × c) ℂ := fun φ => Matrix.of fun p q =>
      ∑ v : g,
        φ (((e.symm (p.1, v)).1, ((e.symm (p.1, v)).2.1, p.2)), (e.symm (p.1, v)).2.2) *
          star (φ (((e.symm (q.1, v)).1, ((e.symm (q.1, v)).2.1, q.2)), (e.symm (q.1, v)).2.2))
    (⨅ i : Fin m, condEnt (ρFC (splitVec55 Ψ σ m i)) σ) - ((2 * Real.logb 2 m : ℝ) : EReal) ≤
      condEnt (ρFC Ψ) σ := by sorry

end SampMinEnt
