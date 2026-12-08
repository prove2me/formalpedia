-- Prove2me | Theorems.hex_71.hex_aa.Thm_TomamichelThesis_PurDist_lemma_3_7
-- name    : TomamichelThesis.PurDist.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:25.874845+00:00
-- url     : https://prove2.me/theorems/71aaa3f8-ba22-52ae-a52f-71b3ed42b86d
-- title:
--   Lemma 3.7 (corrected: requires $\operatorname{rank}\tau\le\operatorname{rank}\rho$) — the equally close extension can be taken as $\bar\tau=X\bar\rho X^\dagger$
-- statement:
--   Let $\rho,\tau\in\mathcal S_\le(\mathcal H)$ with $\operatorname{rank}\tau\le\operatorname{rank}\rho$, and let $\bar\rho\in\mathcal S_\le(\mathcal H\otimes\mathcal H')$ be an extension of $\rho$. Then there is an operator $X\in\mathcal L(\mathcal H)$ such that $\bar\tau=X\bar\rho X^\dagger$ (with $X$ acting as $X\otimes\mathbb 1_{\mathcal H'}$) belongs to $\mathcal S_\le(\mathcal H\otimes\mathcal H')$, is an extension of $\tau$, and satisfies
--   $$P(\rho,\tau)=P(\bar\rho,\bar\tau).$$
--
--   Differences from the source:
--   - correction: no condition relating ρ and τ beyond ρ, τ ∈ S≤(H) → hypothesis rank τ ≤ rank ρ; reason: false as printed: tr_H′(Xρ̄X†) = XρX† has rank ≤ rank ρ, so for ρ = |0⟩⟨0|, τ = 1/2 on H = ℂ² (any extension ρ̄, e.g. H′ = ℂ, ρ̄ = ρ) no X gives an extension of τ; the proof (p. 53) sets X = τ^{1/2}Uρ^{−1/2} with ρ^{−1/2} the generalized inverse, and XρX† = τ^{1/2}UΠ_ρU†τ^{1/2} equals τ exactly when U can carry supp ρ onto a space containing supp τ, i.e. when rank τ ≤ rank ρ; the condition is therefore necessary and sufficient, and it excludes only the cases rank τ > rank ρ, where the claim fails. Evidence in DISPROOF.md
--   - encoding: finite-dimensional Hilbert spaces H, H′ (Section 3.2, p. 47; Section 2.2, p. 34); S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1} (p. 35) → H = ℂ^n, H′ = ℂ^m for finite index types n, m; H ⊗ H′ = ℂ^(n × m); operators are complex matrices; ρ ∈ S≤(H) is IsSubNormalized ρ (PosSemidef, 0 < Re tr ρ ≤ 1); √· and ‖·‖₁ by the continuous functional calculus; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n and the trace of a positive operator is real; same instances
--   - encoding: X ∈ L(H), τ̄ = Xρ̄X† → (X ⊗ₖ 1_m) * ρb * (X ⊗ₖ 1_m)ᴴ; reason: the thesis lets an operator on H act on H ⊗ H′ as X ⊗ 1 (its proof computes tr_H′(τ̄) = XρX†); same operator
-- source:
--   arXiv:1203.2142v2, Lemma 3.7, p. 53

import Mathlib
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
import Definitions.hex_fb.hex_ac.Def_TomamichelThesis_PurDist_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators

open scoped Matrix Kronecker ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Lemma 3.7** (corrected: `rank τ ≤ rank ρ` added), Tomamichel, arXiv:1203.2142v2, p. 53.
Let `ρ, τ ∈ S≤(H)` with `rank τ ≤ rank ρ`, and `ρ̄ ∈ S≤(H ⊗ H′)` an extension of `ρ`. Then there
is an operator `X ∈ L(H)` such that `τ̄ = X ρ̄ X†` (with `X` acting as `X ⊗ 1_{H′}`) lies in
`S≤(H ⊗ H′)`, is an extension of `τ`, and `P(ρ, τ) = P(ρ̄, τ̄)`.

The rank condition is necessary: `tr_{H′}(X ρ̄ X†) = X ρ X†` has rank at most `rank ρ`; as printed
(without it) the lemma fails e.g. for `ρ = |0⟩⟨0|`, `τ = 1/2` on `ℂ²`. -/
theorem lemma_3_7 {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ τ : Matrix n n ℂ) (hρ : IsSubNormalized ρ) (hτ : IsSubNormalized τ)
    (hrank : τ.rank ≤ ρ.rank)
    (ρb : Matrix (n × m) (n × m) ℂ) (hρb : IsSubNormalized ρb) (hext : partialTrace ρb = ρ) :
    ∃ X : Matrix n n ℂ,
      IsSubNormalized ((X ⊗ₖ (1 : Matrix m m ℂ)) * ρb * (X ⊗ₖ (1 : Matrix m m ℂ))ᴴ) ∧
      partialTrace ((X ⊗ₖ (1 : Matrix m m ℂ)) * ρb * (X ⊗ₖ (1 : Matrix m m ℂ))ᴴ) = τ ∧
      TomamichelThesis.Smooth.purifiedDist ρ τ =
        TomamichelThesis.Smooth.purifiedDist ρb ((X ⊗ₖ (1 : Matrix m m ℂ)) * ρb * (X ⊗ₖ (1 : Matrix m m ℂ))ᴴ) := by sorry

end TomamichelThesis.PurDist
