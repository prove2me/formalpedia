-- Prove2me | Theorems.hex_ae.hex_89.Thm_FoxmanQFT_corollary_4_24
-- name    : FoxmanQFT.corollary_4_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:01.501192+00:00
-- url     : https://prove2.me/theorems/ae893d9d-2413-5426-9b4e-3ce4b589acbd
-- title:
--   Corollary 4.24 — Fourier norms versus Schur multiplicities
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d\ge1$ in the semisimple range, $\mathcal B(A)$ its scaled diagram basis, a Fourier basis of $A$ in the orthogonal form, and $m_\rho$ the multiplicity of $\rho$ in the Schur representation. If $d^{-1/2}|A|\le1/2$, then for all $\rho,i,j$:
--
--   1. $\left|\,\|E^\rho_{ij}\|_2^2\cdot d^n/m_\rho-1\right|\le C\,d^{-1/2}|A|$;
--   2. $\left|\,\|E^\rho_{ij}\|_2\cdot\sqrt{d^n/m_\rho}-1\right|\le C\,d^{-1/2}|A|$.
--
--   The Open platform item `SemisimpleQFT.corollary_4_24` states the same bounds without $d\ge1$; at $B_{0,1}(0)$ (or $B_{1,0}(0)$) its regime hypothesis holds vacuously ($1/\sqrt0=0$ in Lean) while $m_\rho=0$, so it is false there. This item replaces the reference.
--
--   Differences from the source:
--   - reading: O(d^{−1/2}|A|) → C d^{−1/2}|A| with an absolute C, under d^{−1/2}|A| ≤ 1/2; reason: the regime of Section 4.5 in which (4.21) holds; explicit absolute constant
--   - reading: the Fourier basis of A → a Fourier basis in the orthogonal form; reason: the bounds come from (4.21), which needs Lemma 4.19 and so the orthogonal form; the paper's bases are in it
--   - encoding: d^{−1/2} → the statement assumes d ≥ 1; reason: d^{−1/2} is undefined at d = 0 (possible only for B_{0,0}, B_{0,1}); in Lean 1/√0 = 0 would make the regime hypothesis hold vacuously there
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Corollary 4.24, p. 29

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Corollary 4.24 (arXiv:2605.05337v2, p. 29). There is an absolute constant `C` such that for
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (with `d ≥ 1` in the semisimple range), its scaled
diagram basis `B(A)`, a Fourier basis in the orthogonal form and `m_ρ` the multiplicity of `ρ` in
the Schur representation, whenever `d^{-1/2} |A| ≤ 1/2`, for all `ρ, i, j`:
1. `|‖E^ρ_{ij}‖₂² · d^n / m_ρ - 1| ≤ C d^{-1/2} |A|`;
2. `|‖E^ρ_{ij}‖₂ · √(d^n / m_ρ) - 1| ≤ C d^{-1/2} |A|`. -/
theorem corollary_4_24 :
    ∃ C : ℝ, ∀ (n d : ℕ) (S : Set (Diagram n)) (Λ J : Type) [Fintype J] [DecidableEq J]
      (F : FourierData (diagramAlgebra S d) Λ J),
      IsStdFamily n d S → IsOrthogonalForm F → 0 < d →
      (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ≤ 1 / 2 →
      ∀ i j : J, F.lab i = F.lab j →
        |(diagBasis S d).norm (F.E i j) ^ 2 * ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ) ∧
        |(diagBasis S d).norm (F.E i j) * Real.sqrt ((d : ℝ) ^ n / (schurMult F i : ℝ)) - 1| ≤
            C * (Nat.card S : ℝ) / Real.sqrt (d : ℝ) := by sorry

end FoxmanQFT
