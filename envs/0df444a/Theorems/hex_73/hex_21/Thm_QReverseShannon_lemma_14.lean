-- Prove2me | Theorems.hex_73.hex_21.Thm_QReverseShannon_lemma_14
-- name    : QReverseShannon.lemma_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:11.045116+00:00
-- url     : https://prove2.me/theorems/7321e978-3e19-563d-8de0-c99a85e8951f
-- title:
--   Lemma 14 — from average-case to worst-case fidelity with a random 1-design
-- statement:
--   Let $V,\tilde V:A\to B\otimes E$ be isometries, $D_A=|A|$, with $\mathrm{Re}\,\langle\Phi_{D_A}|(I\otimes\tilde V^\dagger V)|\Phi_{D_A}\rangle\ge1-\varepsilon$. Let $\mu$ be a probability measure on $D_A\times D_A$ matrices, concentrated on the unitary group, with $\mathbb E_{U\sim\mu}U\rho U^\dagger=I/D_A$ for every density matrix $\rho$. If $U_1,\dots,U_m$ are i.i.d. from $\mu$, then with probability at least $1-D_A(4/e)^{-m\varepsilon/2}$, for every reference $R$ and every unit vector $|\psi\rangle$ on $R\otimes A$, $\frac1m\sum_{i=1}^m|\langle\psi|(I\otimes U_i^\dagger\tilde V^\dagger VU_i)|\psi\rangle|^2\ge1-6\varepsilon$.
--
--   Differences from the source:
--   - reading: ⟨Φ|(I ⊗ Ṽ†V)|Φ⟩ ≥ 1 − ε (86), a complex number compared with a real one → Re⟨Φ|(I ⊗ Ṽ†V)|Φ⟩ ≥ 1 − ε; reason: the weaker hypothesis; a real value ≥ 1 − ε satisfies it, so the Lean lemma covers the printed one
--   - encoding: a distribution μ over U_{D_A} → a probability measure on matrix entry arrays A → A → ℂ (product Borel σ-algebra) that is a.e. unitary; the 1-design condition entrywise; reason: the unitary group is a closed subset of the matrices; the same measures
--   - encoding: 'for any |ψ⟩' → every finite reference R and unit vector ψ on R × A, quantified inside the event; reason: the event of (87) is 'for all ψ'
--   - encoding: U_1, ..., U_m → m ∈ ℕ (m = 0 included); reason: at m = 0 the bound 1 − D_A ≤ 0 makes the claim trivial
--   - encoding: D_A-dimensional system → A nonempty; reason: excludes only the zero-dimensional system, where Φ_{D_A} is undefined
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Lemma 14, p. 26

import Definitions.hex_de.hex_1c.Def_QReverseShannon_Quantum

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Lemma 14, p. 26: "Let `V^{A→BE}` be an
isometry that represents an ideal protocol and `Ṽ^{A→BE}` its approximate realization. Suppose that
we have an average-case fidelity guarantee of the form
`⟨Φ_{D_A}|^{RA}(I ⊗ Ṽ†V)|Φ_{D_A}⟩^{RA} ≥ 1 − ε` (86). Let μ be a distribution over `U_{D_A}` such that
`E_{U∼μ} UρU† = I/D_A` for any density matrix ρ. If `U_1, …, U_m` are drawn i.i.d. from μ, then with
probability `≥ 1 − D_A(4/e)^{−mε/2}`, for any `|ψ⟩`,
`(1/m) ∑_{i=1}^m |⟨ψ|(I ⊗ U_i†Ṽ†VU_i)|ψ⟩|² ≥ 1 − 6ε` (87)."
-/

open Matrix MeasureTheory
open scoped Kronecker

namespace QReverseShannon

open WildeQIT

/-- The maximally entangled state `|Φ_{D}⟩ = D^{-1/2} ∑_a |a⟩|a⟩` on `A ⊗ A`. -/
noncomputable def maxEnt (A : Type) [Fintype A] [DecidableEq A] : A × A → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (Fintype.card A))⁻¹ : ℂ) else 0

/-- **Lemma 14 (average-case to worst-case fidelity).** `D_A = |A|`; `μ` is a (Borel) probability measure
on `D_A × D_A` matrices (entry arrays `A → A → ℂ`) concentrated on the unitary group with `∫ U ρ U† dμ = I/D_A` for every
density matrix `ρ` (a unitary 1-design). If `Re⟨Φ|(I ⊗ Ṽ†V)|Φ⟩ ≥ 1 − ε`, then the `m`-fold product
of `μ` gives probability at least `1 − D_A (4/e)^{−mε/2}` to the set of `(U_1, …, U_m)` such that
for every finite reference `R` and every unit vector `ψ` on `R ⊗ A`,
`(1/m) ∑ᵢ |⟨ψ|(I ⊗ Uᵢ†Ṽ†VUᵢ)|ψ⟩|² ≥ 1 − 6ε`. -/
theorem lemma_14 {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (V Vt : Matrix (B × E) A ℂ) (hV : IsIsometry V)
    (hVt : IsIsometry Vt) (ε : ℝ)
    (hfid : 1 - ε ≤
      (star (maxEnt A) ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ (Vtᴴ * V)) *ᵥ maxEnt A)).re)
    (μ : Measure (A → A → ℂ)) [IsProbabilityMeasure μ]
    (hunit : ∀ᵐ U ∂μ, Matrix.of U ∈ Matrix.unitaryGroup A ℂ)
    (hdesign : ∀ ρ : Matrix A A ℂ, IsDensityOperator ρ → ∀ i j : A,
      ∫ U, (Matrix.of U * ρ * (Matrix.of U)ᴴ) i j ∂μ =
        (((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ)) i j)
    (m : ℕ) :
    ENNReal.ofReal (1 - (Fintype.card A : ℝ) * (4 / Real.exp 1) ^ (-((m : ℝ) * ε) / 2)) ≤
      Measure.pi (fun _ : Fin m => μ)
        {Us : Fin m → A → A → ℂ | ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : R × A → ℂ),
          IsUnitVec ψ → 1 - 6 * ε ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
            ‖star ψ ⬝ᵥ (((1 : Matrix R R ℂ) ⊗ₖ ((Matrix.of (Us i))ᴴ * Vtᴴ * V * Matrix.of (Us i))) *ᵥ
              ψ)‖ ^ 2} := by sorry

end QReverseShannon
