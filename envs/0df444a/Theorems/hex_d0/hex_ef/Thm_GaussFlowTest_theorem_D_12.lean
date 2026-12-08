-- Prove2me | Theorems.hex_d0.hex_ef.Thm_GaussFlowTest_theorem_D_12
-- name    : GaussFlowTest.theorem_D_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:55.145992+00:00
-- url     : https://prove2.me/theorems/d0eff5b0-ff3d-553c-9780-0ccdfb95aad0
-- title:
--   Theorem D.12 — small-gap tolerant testing with $q=\lceil12/\eta\rceil$ copies per block and at most $q+16(b-a)^{-2}\log(2/\delta)$ copies
-- statement:
--   Let $0<\eta\le1$, $0<a\le\eta/100$, $b=(1+\eta)a$, $q=\lceil12/\eta\rceil$ (D.136a) and $0<\delta<1$. For each family $T\in\{G_F,S,G_0,C,G\}$ with more than one state up to global phase (and for $G_F^\sigma$ with inputs promised to have parity $\sigma$), the $q$-copy projector test $P_{T,q}$, repeated on $M$ blocks with a threshold rule on the fraction of rejecting blocks, accepts every unit input with $d_T(\psi)\le a$ and rejects every unit input with $d_T(\psi)\ge b$, each with error at most $\delta/2$, using $qM\le q+16(b-a)^{-2}\log(2/\delta)$ copies (D.137).
--
--   Differences from the source:
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - reading: 'the $q$-copy projector test distinguishes … using at most … copies' → there are a block count $M$ and a threshold $\tau$ for the rule 'accept iff $\bar Y<\tau$' with the copy bound and both errors $\le\delta/2$; reason: the proof's construction via (C.7)
-- source:
--   arXiv:2609.40270v1, Theorem D.12, p. 40

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem D.12** (small-gap tolerant testing), arXiv:2609.40270v1, p. 40.
For each of `G_F, S, G0, C, G` with more than one state up to global phase (and `G_F^σ` for inputs
promised to have parity `σ`), `0 < η ≤ 1`, `0 < a ≤ η/100`, `b = (1 + η)a`, `q = ⌈12/η⌉` (D.136a),
and `0 < δ < 1`: the `q`-copy projector test, repeated on `M` blocks with a threshold rule,
distinguishes `d_T(ψ) ≤ a` from `d_T(ψ) ≥ b` with each error at most `δ/2`, using at most
`q + 16 (b − a)⁻² log(2/δ)` copies (D.137). -/
theorem theorem_D_12 (η a δ : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (ha0 : 0 < a) (ha : a ≤ η / 100)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ (n : ℕ) (T S : Set (Ell2 (Qubits n))) (K : ClosedSubmodule ℂ (Ell2 (Fin ⌈12 / η⌉₊ → Qubits n))),
      ((T = Gf n ∧ S = Set.univ ∧ K = testGFq n ⌈12 / η⌉₊) ∨
        (∃ σ : Fin 2, T = GFsig n σ ∧ S = paritySector n σ ∧ K = testGFq n ⌈12 / η⌉₊) ∨
        (T = slaterSet n ∧ S = Set.univ ∧ K = testSq n ⌈12 / η⌉₊)) →
      (∃ g ∈ T, ∃ g' ∈ T, ∀ θ : ℝ, g' ≠ Complex.exp (θ * Complex.I) • g) →
      ∃ (M : ℕ) (τ : ℝ),
        (((⌈12 / η⌉₊ * M : ℕ) : ℝ) ≤ ⌈12 / η⌉₊ + 16 / ((1 + η) * a - a) ^ 2 * Real.log (2 / δ)) ∧
        ∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → ψ ∈ S →
          (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept M τ (rejProb K ψ)) ∧
          ((1 + η) * a ≤ distTo ψ T → thresholdAccept M τ (rejProb K ψ) ≤ δ / 2)) ∧
    (∀ (n : ℕ) (T : Set (Ell2 (Fin n → ℕ))) (K : ClosedSubmodule ℂ (Ell2 (Fin ⌈12 / η⌉₊ → Fin n → ℕ))),
      ((T = Gb0 n ∧ K = testG0q n ⌈12 / η⌉₊) ∨ (T = Coh n ∧ K = testCq n ⌈12 / η⌉₊) ∨
        (T = Gb n ∧ K = testGq n ⌈12 / η⌉₊)) →
      (∃ g ∈ T, ∃ g' ∈ T, ∀ θ : ℝ, g' ≠ Complex.exp (θ * Complex.I) • g) →
      ∃ (M : ℕ) (τ : ℝ),
        (((⌈12 / η⌉₊ * M : ℕ) : ℝ) ≤ ⌈12 / η⌉₊ + 16 / ((1 + η) * a - a) ^ 2 * Real.log (2 / δ)) ∧
        ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
          (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept M τ (rejProb K ψ)) ∧
          ((1 + η) * a ≤ distTo ψ T → thresholdAccept M τ (rejProb K ψ) ≤ δ / 2)) := by sorry

end GaussFlowTest
