-- Prove2me | Theorems.hex_74.hex_94.Thm_QObliqueEig_corollary_17
-- name    : QObliqueEig.corollary_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:06.631513+00:00
-- url     : https://prove2.me/theorems/74948a49-3bbe-5d47-bb38-60af17ca2689
-- title:
--   Corollary 17 — eigenstate preparation for complex spectra with Õ(c²(α_A+|z₀|)‖Π_in‖²/(ηδ)) queries and O(c‖Π_in‖/η) state preparations
-- statement:
--   There are absolute constants $C>0$, $k\in\mathbb N$, $a_1>0$ such that for every $N\ge1$, oracle ancilla register and known bounds $\alpha_A>0$, $z_0\in\mathbb C$, $\rho>0$, $c\ge1$, $0<\delta<\rho$, $\beta>0$, $\eta_0>0$, $\varepsilon>0$ there is a fixed algorithm with two oracle slots (the block encoding $O_A$ of $A/\alpha_A$, controlled and with inverse; the state preparation $O_\psi$ and its inverse, uncontrolled) using at most $C\frac{c^2(\alpha_A+|z_0|)\beta^2}{\eta_0\delta}\log^k(2+\frac{c\beta}{\eta_0\varepsilon})$ queries to $O_A$ (112) and at most $Cc\beta/\eta_0$ queries to $O_\psi$, $O_\psi^\dagger$ (113), such that for every $A$ whose Riesz projector $\Pi_{\rm in}$ onto the eigenvalues in $\{|z-z_0|<\rho\}$ has $\|\Pi_{\rm in}\|\le\beta$ and whose compressions $A_{\rm in}-z_0I$, $(A_{\rm out}-z_0I)^{-1}$ admit spectral sets $\mathcal K_{\rm in}\subseteq\{|z|\le\rho-\delta\}$, $\mathcal K_{\rm out}\subseteq\{|z|\le1/(\rho+\delta)\}$ with constant $c$ (111), every exact block encoding of $A/\alpha_A$ and every unitary $O_\psi$ with $|\psi\rangle=O_\psi|0\rangle$ and $\eta=\|\Pi_{\rm in}|\psi\rangle\|\ge\eta_0$, the heralded output $(\langle0|\otimes I)U|0\rangle|0\rangle$ has norm at least $a_1$ and its normalization is within $\varepsilon$ of $\Pi_{\rm in}|\psi\rangle/\eta$. In particular this holds (1) with $c=1+\sqrt2$ when $\mathcal W(A_{\rm in}-z_0I)$, $\mathcal W((A_{\rm out}-z_0I)^{-1})$ satisfy (111); (2) with $c=\kappa_V$ when $A_{\rm in}$, $A_{\rm out}$ are diagonalizable and $\mathrm{Spec}(A_{\rm in}-z_0I)$, $\mathrm{Spec}((A_{\rm out}-z_0I)^{-1})$ satisfy (111).
--
--   Differences from the source:
--   - reading: "the projected state Π_in|ψ⟩/η can be prepared" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: "prepared to accuracy ε" → heralded preparation: the output (⟨0|⊗I)U|0⟩|0⟩ has norm ≥ a_1 (an absolute success amplitude) and, normalized, is ε-close to Π_in|ψ⟩/η; reason: the proof (p. 35) uses fixed-point amplitude amplification "to constant success amplitude"; the count (113) has no log factor, which rules out a near-deterministic reading
--   - reading: ‖Π_in‖ and η: β ≥ ‖Π_in‖, η_0 ≤ η = ‖Π_in ψ‖ → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: O_ψ and its inverse → second oracle slot, applied as I ⊗ O_ψ or its adjoint, uncontrolled; reason: as printed ("queries to O_ψ and its inverse")
--   - encoding: the Riesz projector onto the invariant subspace with eigenvalues in {|z − z_0| < ρ} → spectralProj A (ball z_0 ρ); reason: by Lemma 1
--   - encoding: κ_V (48) → BlocksDiag A Π κ with a known bound κ ≥ 1; reason: taking κ := κ_V gives the source
--   - encoding: |ψ⟩ = O_ψ|0⟩ (a state of the N-dimensional system) → N ≥ 1 and |0⟩ the first basis vector; reason: an N = 0 system has no state
-- source:
--   arXiv:2609.40254v1, Corollary 17, p. 34

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Corollary 17** (Eigenstate preparation; arXiv:2609.40254v1, p. 34), in the known-bounds
algorithm reading (p. 20) with a heralded output. There are absolute constants `C > 0`, `k ∈ ℕ` and
`a₁ > 0` such that for every `N ≥ 1`, oracle ancilla register and known bounds `α_A > 0`, `z₀ ∈ ℂ`,
`ρ > 0`, `c ≥ 1`, `0 < δ < ρ`, `β ≥ ‖Π_in‖`, `η₀ > 0` (a lower bound on the overlap
`η = ‖Π_in|ψ⟩‖`) and `ε > 0`, there is a fixed algorithm with two oracle slots — slot `0` the block
encoding `O` of `A/α_A` (controlled, with inverse), slot `1` the state preparation `O_ψ` (and its
inverse, uncontrolled) — making at most `C (c²(α_A + |z₀|)β²/(η₀δ)) log^k(2 + cβ/(η₀ε))` queries to `O`
(112) and at most `C cβ/η₀` queries to `O_ψ`, `O_ψ†` (113), such that for every `A` whose Riesz
projector `Π_in` onto the eigenvalues in `{|z − z₀| < ρ}` has `‖Π_in‖ ≤ β`, whose compressions
`A_in − z₀I`, `(A_out − z₀I)⁻¹` admit spectral sets `K_in ⊆ {|z| ≤ ρ − δ}`, `K_out ⊆ {|z| ≤ 1/(ρ+δ)}`
with constant `c` (111), every exact block encoding `O` of `A/α_A` and every unitary `O_ψ` with
`|ψ⟩ = O_ψ|0⟩` and `η ≥ η₀`: the output `(⟨0|⊗I)U|0⟩|0⟩` has norm (success amplitude) at least `a₁`
and, normalized, is within `ε` of `Π_in|ψ⟩/η`. In particular this holds
1. with `c = 1 + √2` when `W(A_in − z₀I)` and `W((A_out − z₀I)⁻¹)` satisfy (111);
2. with `c = κ_V` (48) when `A_in`, `A_out` are diagonalizable and `Spec(A_in − z₀I)`,
   `Spec((A_out − z₀I)⁻¹)` satisfy (111). -/
theorem corollary_17 :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∃ a₁ : ℝ, 0 < a₁ ∧
    (∀ (N : ℕ) (hN : 0 < N) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc)
      (αA : ℝ) (z₀ : ℂ) (ρ c δ β η₀ ε : ℝ),
      0 < αA → 0 < ρ → 1 ≤ c → 0 < δ → δ < ρ → 0 < β → 0 < η₀ → 0 < ε →
      ∃ alg : QueryAlg Anc (Fin N) 2,
        (alg.count 0 : ℝ) ≤ C * (c ^ 2 * (αA + ‖z₀‖) * β ^ 2 / (η₀ * δ)) * Real.log (2 + c * β / (η₀ * ε)) ^ k ∧
        (alg.count 1 : ℝ) ≤ C * (c * β / η₀) ∧
        (∀ i : Fin alg.q, alg.slot i = 1 → ∀ w, alg.ctrl i w = true) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A (Metric.ball z₀ ρ)) ≤ β →
          (∃ Kin Kout : Set ℂ,
            IsSpectralSet (V := inSub (spectralProj A (Metric.ball z₀ ρ))) Kin c (shiftIn A (spectralProj A (Metric.ball z₀ ρ)) z₀) ∧
            IsSpectralSet (V := outSub (spectralProj A (Metric.ball z₀ ρ))) Kout c (shiftOutInv A (spectralProj A (Metric.ball z₀ ρ)) z₀) ∧
            Kin ⊆ Metric.closedBall 0 (ρ - δ) ∧ Kout ⊆ Metric.closedBall 0 (1 / (ρ + δ))) →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
          ∀ Oψ : Matrix (Fin N) (Fin N) ℂ, Oψ ∈ Matrix.unitaryGroup (Fin N) ℂ →
            η₀ ≤ vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) →
            a₁ ≤ vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) ∧
            vnorm (fun s =>
              alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩ s /
                  (vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) : ℂ) -
                ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) s /
                  (vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) : ℂ)) ≤ ε) ∧
    (∀ (N : ℕ) (hN : 0 < N) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc)
      (αA : ℝ) (z₀ : ℂ) (ρ δ β η₀ ε : ℝ),
      0 < αA → 0 < ρ → 0 < δ → δ < ρ → 0 < β → 0 < η₀ → 0 < ε →
      ∃ alg : QueryAlg Anc (Fin N) 2,
        (alg.count 0 : ℝ) ≤ C * ((1 + Real.sqrt 2) ^ 2 * (αA + ‖z₀‖) * β ^ 2 / (η₀ * δ)) *
          Real.log (2 + (1 + Real.sqrt 2) * β / (η₀ * ε)) ^ k ∧
        (alg.count 1 : ℝ) ≤ C * ((1 + Real.sqrt 2) * β / η₀) ∧
        (∀ i : Fin alg.q, alg.slot i = 1 → ∀ w, alg.ctrl i w = true) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A (Metric.ball z₀ ρ)) ≤ β →
          numRange (V := inSub (spectralProj A (Metric.ball z₀ ρ))) (shiftIn A (spectralProj A (Metric.ball z₀ ρ)) z₀) ⊆ Metric.closedBall 0 (ρ - δ) →
          numRange (V := outSub (spectralProj A (Metric.ball z₀ ρ))) (shiftOutInv A (spectralProj A (Metric.ball z₀ ρ)) z₀) ⊆
            Metric.closedBall 0 (1 / (ρ + δ)) →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
          ∀ Oψ : Matrix (Fin N) (Fin N) ℂ, Oψ ∈ Matrix.unitaryGroup (Fin N) ℂ →
            η₀ ≤ vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) →
            a₁ ≤ vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) ∧
            vnorm (fun s =>
              alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩ s /
                  (vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) : ℂ) -
                ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) s /
                  (vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) : ℂ)) ≤ ε) ∧
    (∀ (N : ℕ) (hN : 0 < N) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc)
      (αA : ℝ) (z₀ : ℂ) (ρ κ δ β η₀ ε : ℝ),
      0 < αA → 0 < ρ → 1 ≤ κ → 0 < δ → δ < ρ → 0 < β → 0 < η₀ → 0 < ε →
      ∃ alg : QueryAlg Anc (Fin N) 2,
        (alg.count 0 : ℝ) ≤ C * (κ ^ 2 * (αA + ‖z₀‖) * β ^ 2 / (η₀ * δ)) * Real.log (2 + κ * β / (η₀ * ε)) ^ k ∧
        (alg.count 1 : ℝ) ≤ C * (κ * β / η₀) ∧
        (∀ i : Fin alg.q, alg.slot i = 1 → ∀ w, alg.ctrl i w = true) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A (Metric.ball z₀ ρ)) ≤ β →
          BlocksDiag A (spectralProj A (Metric.ball z₀ ρ)) κ →
          spectrum ℂ (shiftIn A (spectralProj A (Metric.ball z₀ ρ)) z₀) ⊆ Metric.closedBall 0 (ρ - δ) →
          spectrum ℂ (shiftOutInv A (spectralProj A (Metric.ball z₀ ρ)) z₀) ⊆ Metric.closedBall 0 (1 / (ρ + δ)) →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
          ∀ Oψ : Matrix (Fin N) (Fin N) ℂ, Oψ ∈ Matrix.unitaryGroup (Fin N) ℂ →
            η₀ ≤ vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) →
            a₁ ≤ vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) ∧
            vnorm (fun s =>
              alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩ s /
                  (vnorm (alg.heraldedVec ![O, liftSys Oψ] a₀ ⟨0, hN⟩) : ℂ) -
                ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) s /
                  (vnorm ((spectralProj A (Metric.ball z₀ ρ)) *ᵥ (fun s => Oψ s ⟨0, hN⟩)) : ℂ)) ≤ ε) := by sorry

end QObliqueEig
