-- Prove2me | Theorems.hex_c0.hex_d7.Thm_QCapStrongConverse_lemma_12
-- name    : QCapStrongConverse.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:23.72014+00:00
-- url     : https://prove2.me/theorems/c0d71c45-c225-5d33-a286-3a422dac70ea
-- title:
--   Lemma 12 — local support estimate $\mathrm{Tr}[(I-P_i)\zeta]\le2\kappa^2s^2$ and $\mathrm{Tr}[(I_X\otimes(I-P_i))\xi]\le2\kappa^2s^2$
-- statement:
--   Set $\kappa:=\sqrt{\dim B-1}+(\dim B)^{1/4}\sqrt{\dim E-1}$ (83), with $\dim B,\dim E$ the local dimensions of the dilation $U$. Fix $n\ge1$. For every $0<s\le1/2$ and every site $i$:
--   the coherent-information tilted state (79) — built with the optimizers of Lemma 6 from the Stinespring output $\omega_{RB^nE^n}$ of a pure input extension $\psi_{RA^n}$, here with $\omega_{B^n}>0$ and $\omega_{E^n}>0$ — satisfies
--   $$\mathrm{Tr}[(I-P_i)\zeta_{B^nE^n}]\le2\kappa^2s^2;\qquad(84)$$
--   and for every finite family of pure inputs $\psi^x_{A^n}$ and every saddle data of Lemma 9 for $\omega^x_{B^nE^n}=U^{\otimes n}\psi^x_{A^n}(U^{\otimes n})^\dagger$, the Holevo tilted state (82) satisfies
--   $$\mathrm{Tr}[(I_X\otimes(I-P_i))\xi_{XB^nE^n}]\le2\kappa^2s^2.\qquad(85)$$
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - reading: the tilted state in Eq. (79), 'with the optimizers from Lemma 6' → hypotheses $\omega_{B^n}>0$ and $\omega_{E^n}>0$ (positive definite) on the Stinespring output of the pure $\psi_{RA^n}$; reason: (79) takes its optimizers from Lemma 6, whose hypotheses these are; Proposition 14's proof applies Lemma 12 only to such inputs (p. 19)
--   - encoding: a pure input extension $\psi_{RA^n}$, a finite family of pure inputs and its saddle data → any finite reference type $R$ and pure $\psi$; unit vectors $\varphi_x$, $x\in$ `Fin k`, $k\ge1$, and all `IsSaddleData` for the vectors $U^{\otimes n}\varphi_x$; reason: the paper places no restriction on the reference, the family or the saddle pair
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 12, p. 16, Eqs. (83)-(85)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 12 (Local support estimate).** arXiv:2609.08998v1, Lemma 12, p. 16, Eqs. (83)–(85).
Fix `n ≥ 1`, the product isometry `U^{⊗n}` and `κ = √(dim B − 1) + (dim B)^{1/4} √(dim E − 1)`
(local dimensions of the given dilation). For every `0 < s ≤ 1/2` and every site `i`:
(84) for the Stinespring output `ω_{RBⁿEⁿ}` of a pure `ψ_{RAⁿ}` with `ω_{Bⁿ} > 0`, `ω_{Eⁿ} > 0`
(the setting of Lemma 6, whose optimizers define (79)), the tilted state `ζ_{BⁿEⁿ}` (79) satisfies
`Tr[(I − P_i)ζ] ≤ 2κ²s²`;
(85) for every finite family of pure inputs `ψ^x_{Aⁿ}` and every saddle data of Lemma 9 for
`ω^x_{BⁿEⁿ} = U^{⊗n}ψ^x(U^{⊗n})†`, the Holevo tilted state (82) satisfies
`Tr[(I_X ⊗ (I − P_i))ξ_{XBⁿEⁿ}] ≤ 2κ²s²`. -/
theorem lemma_12 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {R : Type*} [Fintype R] [DecidableEq R]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (n : ℕ) (hn : 1 ≤ n)
    (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    -- (84)
    (∀ ψ : Matrix (R × (Fin n → A)) (R × (Fin n → A)) ℂ, IsPure ψ →
      (ptraceRight (ptraceLeft (stineOutRef (tensorPow U n) ψ))).PosDef →
      (ptraceLeft (ptraceLeft (stineOutRef (tensorPow U n) ψ))).PosDef →
      ∀ i : Fin n,
        (Matrix.trace ((1 - localProj U n i) *
          tiltedState (ptraceLeft (stineOutRef (tensorPow U n) ψ)) s)).re
          ≤ 2 * kappa (Fintype.card B) (Fintype.card E) ^ 2 * s ^ 2) ∧
    -- (85)
    (∀ (k : ℕ), 0 < k → ∀ φ : Fin k → (Fin n → A) → ℂ, (∀ x, IsUnitVec (φ x)) →
      ∀ (p : Fin k → ℝ) (σ : Matrix (Fin n → B) (Fin n → B) ℂ)
        (τ : Fin k → Matrix (Fin n → E) (Fin n → E) ℂ),
        IsSaddleData (famOut (tensorPow U n) φ) s p σ τ →
        ∀ i : Fin n,
          (Matrix.trace (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 - localProj U n i)) *
            xiXBE (famOut (tensorPow U n) φ) s p σ τ)).re
            ≤ 2 * kappa (Fintype.card B) (Fintype.card E) ^ 2 * s ^ 2) := by sorry

end QCapStrongConverse
