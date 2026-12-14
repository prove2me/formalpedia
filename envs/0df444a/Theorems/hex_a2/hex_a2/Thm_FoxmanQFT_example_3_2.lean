-- Prove2me | Theorems.hex_a2.hex_a2.Thm_FoxmanQFT_example_3_2
-- name    : FoxmanQFT.example_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:06.083093+00:00
-- url     : https://prove2.me/theorems/a2a24b35-3ed9-5bc3-8298-9f5695ac1e02
-- title:
--   Example 3.2 — Fourier transform of $P_1(d)$ in the basis $\{I,P\}$
-- statement:
--   Let $d$ be a positive integer and $P_1(d)$ the partition algebra on one column, spanned by the identity $I$ and the point diagram $P$, with the unscaled computational basis $\{I,P\}$. For every Fourier isomorphism of $P_1(d)$:
--
--   1. there are exactly two irreps, both one-dimensional, $\rho_\square$ and $\rho_\varnothing$, with $\rho_\square(I)=1,\ \rho_\square(P)=0,\ \rho_\varnothing(I)=1,\ \rho_\varnothing(P)=d$ (3.5);
--   2. the Fourier basis is $E^{\rho_\square}_{11}=I-\tfrac1dP$ and $E^{\rho_\varnothing}_{11}=\tfrac1dP$ (3.10)–(3.11), with $\|E^{\rho_\square}_{11}\|_2=\sqrt{d^2+1}/d$ and $\|E^{\rho_\varnothing}_{11}\|_2=1/d$;
--   3. $$\mathrm{FT}|I\rangle=\frac{d}{\sqrt{d^2+1}}|\rho_\square,1,1\rangle,\qquad \mathrm{FT}|P\rangle=-\frac{1}{\sqrt{d^2+1}}|\rho_\square,1,1\rangle+|\rho_\varnothing,1,1\rangle$$ (3.14), (3.17);
--   4. $\mathrm{FT}_{P_1(d)}$ is not unitary.
--
--   The example shows that the Fourier transform of a non-group algebra need not be unitary.
--
--   Differences from the source:
--   - reading: the basis {I, P} → the unscaled diagram basis; reason: footnote 20: this example does not use the rescaled basis (4.10)
--   - reading: `not unitary, and cannot be implemented exactly on a quantum computer` → FT† FT ≠ I; reason: non-unitarity is the mathematical content; exact implementability by a circuit is equivalent to unitarity
--   - encoding: d a parameter with P² = dP → d a positive integer; reason: P_1(d) is semisimple exactly for d ≠ 0, and the paper takes d ∈ ℤ≥0 (p. 25)
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Example 3.2, p. 19

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Example 3.2 (arXiv:2605.05337v2, p. 19). Let `d` be a positive integer and take the partition
algebra `P_1(d)`, spanned by the identity diagram `I` and the point diagram `P = p_1`, with the
unscaled computational basis `{I, P}`. For any Fourier isomorphism of `P_1(d)`:
`P_1(d)` has exactly two irreps, both one-dimensional, `ρ_□` and `ρ_∅`, with
`ρ_□(I) = 1, ρ_□(P) = 0, ρ_∅(I) = 1, ρ_∅(P) = d` (3.5); the Fourier basis is
`E^{ρ_□}_{11} = I - P/d`, `E^{ρ_∅}_{11} = P/d` (3.10)–(3.11), with norms `√(d²+1)/d` and `1/d`;
`FT|I⟩ = (d/√(d²+1)) |ρ_□⟩` (3.14) and `FT|P⟩ = -(1/√(d²+1)) |ρ_□⟩ + |ρ_∅⟩` (3.17); and `FT_{P_1(d)}`
is not unitary. -/
theorem example_3_2 (d : ℕ) (hd : 0 < d) {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra (partitionSet 1) d) Λ J) :
    ∃ iB iE : J,
      F.lab iB ≠ F.lab iE ∧ (∀ j : J, j = iB ∨ j = iE) ∧
      F.rep (diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩) iB iB = 1 ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iB iB = 0 ∧
      F.rep (diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩) iE iE = 1 ∧
      F.rep (diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩) iE iE = (d : ℂ) ∧
      F.E iB iB = diag (partitionSet 1) d ⟨one 1, Set.mem_univ _⟩ -
        (1 / (d : ℂ)) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ∧
      F.E iE iE = (1 / (d : ℂ)) • diag (partitionSet 1) d ⟨pointGen 1 1, Set.mem_univ _⟩ ∧
      (diagBasisUnscaled (partitionSet 1) d).norm (F.E iB iB) =
        Real.sqrt ((d : ℝ) ^ 2 + 1) / d ∧
      (diagBasisUnscaled (partitionSet 1) d).norm (F.E iE iE) = 1 / (d : ℝ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩ ⟨one 1, Set.mem_univ _⟩ =
        ((d / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩ ⟨one 1, Set.mem_univ _⟩ = 0 ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iB, iB), rfl⟩ ⟨pointGen 1 1, Set.mem_univ _⟩ =
        ((-1 / Real.sqrt ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) ∧
      F.FT (diagBasisUnscaled (partitionSet 1) d) ⟨(iE, iE), rfl⟩ ⟨pointGen 1 1, Set.mem_univ _⟩ = 1 ∧
      (F.FT (diagBasisUnscaled (partitionSet 1) d)).conjTranspose *
        F.FT (diagBasisUnscaled (partitionSet 1) d) ≠ 1 := by sorry

end FoxmanQFT
