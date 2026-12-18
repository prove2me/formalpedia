-- Prove2me | Theorems.hex_7f.hex_1e.Thm_SwapSchur_lemma_6
-- name    : SwapSchur.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.104324+00:00
-- url     : https://prove2.me/theorems/7f1efd32-2c9c-5ae1-afd0-dc3df28d95b0
-- title:
--   Lemma 6: in the (2,1^{k−1}) component, antisymmetry on k qudits fixes the multiplicity state up to phase (|η_λ⟩ for the canonical subset)
-- statement:
--   Let $\lambda=(2,1^{k-1})$ on $k+1$ qudits ($k\ge1$) and $S$ a set of $k$ qudits. Within the $\lambda$-isotypic component, every state fully antisymmetric on $S$ has the form $\omega_\lambda\otimes|\eta_{\lambda,S}\rangle\langle\eta_{\lambda,S}|$ with $|\eta_{\lambda,S}\rangle$ determined by $S$ up to a phase, and $|\eta_{\lambda,S}\rangle=|\eta_\lambda\rangle$ for $S=\{1,\dots,k\}$. Basis-free:
--
--   1. for every permutation $\pi$ with $\pi(\{0,\dots,k-1\})=S$, $\mathrm{range}\,\Pi_\lambda\cap\mathrm{range}\,\Pi^-_S=\mathrm{span}\{U^{\otimes(k+1)}P_\pi|\phi_\lambda\rangle:U\in SU(d)\}$;
--   2. for $S=\{0,\dots,k-1\}$ (the paper's $\{1,\dots,k\}$), $\mathrm{range}\,\Pi_\lambda\cap\mathrm{range}\,\Pi^-_S=\mathrm{span}\{U^{\otimes(k+1)}|\phi_\lambda\rangle:U\in SU(d)\}$.
--
--   Differences from the source:
--   - reading: "any state in the λ-isotypic component that is fully antisymmetric on S must be of the form ω_λ ⊗ |η_{λ,S}⟩⟨η_{λ,S}|", |η_{λ,S}⟩ unique up to phase → range Π_λ ∩ range Π⁻_S = span{U^{⊗(k+1)} P_π ϕ_λ} (= Q^d_λ ⊗ span{p_λ(π)η_λ}) for every π mapping {0, …, k−1} onto S; reason: a state is supported in that subspace iff it has the printed form; |η_{λ,S}⟩ = p_λ(π)|η_λ⟩ as in (F23); basis-free
--   - encoding: λ = (2, 1^{k−1}) on k + 1 qudits, d ≥ k → a partition lam ⊢ k + 1 with at most d rows whose row lengths are 2 :: replicate (k − 1) 1, and k ≥ 1; reason: Lean convention; such a partition exists exactly when d ≥ k and is unique, so d ≥ k needs no separate hypothesis
--   - encoding: qudits {1, …, k + 1}, canonical S = {1, …, k} → Fin (k + 1), canonical S = {0, …, k − 1}, the first column of the layout of ϕ_λ; reason: Lean convention
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 6, p. 42

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 6** (uniqueness of the antisymmetric multiplicity state), arXiv:2610.02103v1, pp. 42-43.
Let `λ = (2, 1^{k−1})` on `k + 1` qudits (`k ≥ 1`; `d ≥ k` follows from `λ` having `k` rows and at most `d`) and `S` any set of `k` qudits. Within
the `λ`-isotypic component, antisymmetry on `S` fixes the multiplicity state: every state of the
component that is fully antisymmetric on `S` has the form `ω_λ ⊗ |η_{λ,S}⟩⟨η_{λ,S}|`, with
`|η_{λ,S}⟩ = p_λ(π)|η_λ⟩` for any permutation `π` mapping the canonical subset onto `S`; for the
canonical subset `S = {1, …, k}` (positions `0, …, k − 1`), `|η_{λ,S}⟩ = |η_λ⟩`. Basis-free form:
(i) `range Π_λ ∩ range Π⁻_S = span{U^{⊗(k+1)} P_π |ϕ_λ⟩ : U ∈ SU(d)}` (`= Q^d_λ ⊗ span{|η_{λ,S}⟩}`)
for every `π` with `π({0, …, k−1}) = S`;
(ii) for `S = {0, …, k−1}`, `range Π_λ ∩ range Π⁻_S = span{U^{⊗(k+1)} |ϕ_λ⟩ : U ∈ SU(d)}`. -/
theorem lemma_6 {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let φ : Vec (k + 1) d := repState (k + 1) d lam.val
    (∀ S : Finset (Fin (k + 1)), ∀ π : Equiv.Perm (Fin (k + 1)),
      (firstK (k + 1) k).image π = S →
      LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
          LinearMap.range (Matrix.mulVecLin (antisymOn d S)) =
        Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
          tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ (P (k + 1) d π *ᵥ φ))) ∧
    LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
        LinearMap.range (Matrix.mulVecLin (antisymOn d (firstK (k + 1) k))) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ φ) := by sorry

end SwapSchur
