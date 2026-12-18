-- Prove2me | Theorems.hex_86.hex_84.Thm_NLTMGauged_lemma_7
-- name    : NLTMGauged.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:19.933545+00:00
-- url     : https://prove2.me/theorems/86842b56-9109-5341-8491-fae69dc2c3ca
-- title:
--   Lemma 7 — protected logical subsystem: one onto isometry C ⊗ G_t → V_t under which every operator with 2t + |supp O| < d(C) acts as I_C ⊗ B_O
-- statement:
--   Let $\mathcal C\ne0$ be a code on $n$ qubits and $0\le t\le n$ an integer with $2t<d(\mathcal C)$. There are a Hilbert space $G_t$ and an onto isometry $W_t:\mathcal C\otimes G_t\to V_t$ such that every operator $O$ with $2t+|\mathrm{supp}\,O|<d(\mathcal C)$ satisfies $W_t^\dagger OW_t=I_{\mathcal C}\otimes B_O$ for some operator $B_O$ on $G_t$. The same $W_t$ serves every $O$.
--
--   Differences from the source:
--   - encoding: the logical factor C → ℂ^{dim C} (W's first tensor factor Fin (dim C)); reason: any identification C ≅ ℂ^{dim C} by a unitary transports one form to the other
--   - encoding: isometry W : ℂ^a ⊗ G → H with image X; G a finite-dimensional Hilbert space → matrix W indexed by Fin a × (basis of G) with W†W = 1 and range W = X; G = ℂ^g; reason: every finite-dimensional Hilbert space is ℂ^g; I ⊗ B is Matrix.kronecker 1 B
--   - encoding: d(C) ∈ ℕ (smallest support of a detected operator) → codeDistance C ∈ ℕ∞, ⊤ when no operator is detected; comparisons with reals via ENNReal.ofReal; reason: no instance changes; for dim C = 1 the paper's minimum is over an empty set
--   - encoding: operator supported on at most u sites/qubits → (opSupport O).card ≤ u; reason: opSupport is the set of sites on which O acts nontrivially
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 7, p. 6

import Mathlib
import Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code

open Matrix

namespace NLTMGauged

/-- **Lemma 7** (protected logical subsystem, arXiv:2609.40220v1, p. 6). Let `C ≠ 0` be a code on
`n` qubits and `0 ≤ t ≤ n` with `2t < d(C)`. There are a Hilbert space `G_t = ℂ^g` and an onto
isometry `W_t : C ⊗ G_t → V_t` (here `C ≅ ℂ^{dim C}`) such that every operator `O` with
`2t + |supp O| < d(C)` satisfies `W_t† O W_t = I_C ⊗ B_O` for some operator `B_O` on `G_t`. The
same `W_t` serves every `O`. -/
theorem lemma_7 (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (hC : C ≠ ⊥) (t : ℕ)
    (ht : t ≤ n) (hd : ((2 * t : ℕ) : ℕ∞) < codeDistance C) :
    ∃ g : ℕ, ∃ W : Matrix (Fin n → Fin 2) (Fin (Module.finrank ℂ C) × Fin g) ℂ,
      Wᴴ * W = 1 ∧ matRange W = errorSpace C t ∧
      ∀ O : QOp (Fin n),
        ((2 * t + (opSupport (d := fun _ : Fin n => 2) O).card : ℕ) : ℕ∞) < codeDistance C →
        ∃ B : Matrix (Fin g) (Fin g) ℂ,
          Wᴴ * O * W =
            Matrix.kronecker (1 : Matrix (Fin (Module.finrank ℂ C)) (Fin (Module.finrank ℂ C)) ℂ)
              B := by sorry

end NLTMGauged
