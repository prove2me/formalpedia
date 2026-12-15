-- Prove2me | Theorems.hex_76.hex_4a.Thm_SpecBeyondKW_lemma_4_4
-- name    : SpecBeyondKW.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:52.238945+00:00
-- url     : https://prove2.me/theorems/764acf17-8819-52e3-ab19-bdcd069c2172
-- title:
--   Lemma 4.4 — trace of a permutation-invariant A against (I + εB)^{⊗ℓ}
-- statement:
--   Suppose $A$ acts on $(\mathbb C^D)^{\otimes\ell}$ and commutes with $P(\pi)$ for all $\pi\in S_\ell$, and let $B$ be any operator on $\mathbb C^D$. Then for any $\varepsilon$,
--   $$\mathrm{tr}(A(I+\varepsilon B)^{\otimes\ell})=\sum_{m=0}^{\ell}\varepsilon^m\binom{\ell}{m}\mathrm{tr}\big(A(B^{\otimes m}\otimes I^{\otimes(\ell-m)})\big).$$
--
--   Differences from the source:
--   - reading: "for any ε" → every ε ∈ ℂ; reason: the identity is polynomial in ε; the proof is valid over ℂ
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 4.4, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 4.4** (computation of a trace), arXiv:2607.27117v1, p. 27. Let `A` be a permutationally invariant
operator on `(ℂ^D)^{⊗ℓ}` (`A P(π) = P(π) A` for every `π ∈ S_ℓ`) and `B` any operator on `ℂ^D`.
For every `ε`,
`tr(A (I + εB)^{⊗ℓ}) = Σ_{m=0}^{ℓ} εᵐ binom(ℓ, m) tr(A (B^{⊗m} ⊗ I^{⊗(ℓ−m)}))`.
Here `B^{⊗m} ⊗ I^{⊗(ℓ−m)}` acts by `B` on the first `m` registers; `ε` is any complex number;
`P(π)` and `X^{⊗ℓ}` are the published `permMatrix` and `tensorPower`. -/
theorem lemma_4_4 (D ℓ : ℕ) (A : Matrix (Fin ℓ → Fin D) (Fin ℓ → Fin D) ℂ)
    (hA : ∀ π : Equiv.Perm (Fin ℓ), A * permMatrix ℓ π = permMatrix ℓ π * A)
    (B : Matrix (Fin D) (Fin D) ℂ) (ε : ℂ) :
    (A * tensorPower ℓ (1 + ε • B)).trace =
      ∑ m ∈ Finset.range (ℓ + 1), ε ^ m * (ℓ.choose m : ℂ) *
        (A * Matrix.of (fun i j : Fin ℓ → Fin D => ∏ t : Fin ℓ,
          if t.val < m then B (i t) (j t) else (1 : Matrix (Fin D) (Fin D) ℂ) (i t) (j t))).trace := by sorry

end SpecBeyondKW
