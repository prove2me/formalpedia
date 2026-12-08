-- Prove2me | Theorems.hex_4f.hex_ea.Thm_IndistCorr_eq_42_magic_decomposition
-- name    : IndistCorr.eq_42_magic_decomposition
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:52.661057+00:00
-- url     : https://prove2.me/theorems/4feae693-5840-54a5-838b-829021961ce4
-- title:
--   Eq. (42): in any magic basis every $U\in G$ is $V_1U_dV_2$ with $V_1,V_2\in H$, $U_d$ diagonal — two qubits, two fermions in $\mathbb C^4$, two bosons in $\mathbb C^2$
-- statement:
--   In each of the three systems — two qubits ($d=4$, $G=SU(4)$, $H=SU(2)\otimes SU(2)$), two fermions with a four-dimensional single-particle space ($d=6$, $G=SU(6)$, $H=SU(4)$), two bosons with a two-dimensional single-particle space ($d=3$, $G=SU(3)$, $H=SU(2)$) — every unitary $U\in G$ of the full Hilbert space can be written in any magic basis as
--   $$U=V_1U_dV_2\qquad(42)$$
--   with $V_1,V_2\in H$ (in its $d$-dimensional representation) and $U_d\in G$ diagonal. A magic basis is any orthonormal basis of $D$-invariant vectors.
--
--   Differences from the source:
--   - encoding: G = SU(d) and H = [SU(2)⊗SU(2), SU(4), SU(2)] "in its d-dimensional representation"; "written in a magic basis" → d×d matrices in the fixed orthonormal bases of Def_IndistCorr_TwoBody; H = {A ⊗ B} resp. the image of U ↦ U⊗U on the antisymmetric / symmetric subspace; a magic basis is a unitary Q with M Q̄ = Q and "U written in Q" is Q†UQ; reason: coordinates in a fixed orthonormal basis; the paper identifies H with this representation (p. 17)
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (42), p. 18 (PDF 18)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (42)** (arXiv:quant-ph/0203060v1, p. 18). In each of the three systems — two qubits
(`G = SU(4)`, `H = SU(2)⊗SU(2)`), two fermions with a four-dimensional single-particle space
(`G = SU(6)`, `H = SU(4)`), two bosons with a two-dimensional single-particle space (`G = SU(3)`,
`H = SU(2)`) — every `U ∈ G` can be written in any magic basis as `U = V₁ U_d V₂` with
`V₁, V₂ ∈ H` and `U_d ∈ G` diagonal. -/
theorem eq_42_magic_decomposition :
    HasMagicDecomposition qubitDualMat qubitLocal ∧
      HasMagicDecomposition fermDualMat fermLocal ∧
      HasMagicDecomposition bosDualMat bosLocal := by sorry

end IndistCorr
