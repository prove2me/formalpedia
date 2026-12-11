-- Prove2me | Theorems.hex_68.hex_8f.Thm_MFHeisGibbs_oft_Rn_invariance
-- name    : MFHeisGibbs.oft_Rn_invariance
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:43:33.031753+00:00
-- url     : https://prove2.me/theorems/688f3b7e-093d-59d2-a3f8-66cd273a6ba1
-- title:
--   Invariance of the rotation sector and its complement under the OFT Lindbladian
-- statement:
--   For the mean-field Heisenberg model on $n\ge2$ qubits, $\beta,\sigma>0$ and a continuous filter $f$ with the KMS relation, the OFT Lindbladian $\mathcal L_{F,\sigma}$ maps the sector $R_n$ into itself and maps its Hilbert–Schmidt orthogonal complement $R_n^{\perp}$ into itself. Proof idea: $\mathcal L_{F,\sigma}$ is built from the $SU(2)$-covariant, permutation-invariant family of single-site Pauli jumps, so it commutes with the symmetry actions defining $R_n$; the same covariance holds for its Hilbert–Schmidt adjoint, which gives invariance of the complement.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

namespace MFHeisGibbs

/-- **Invariance of `R_n` and `R_n^⊥` under the OFT Lindbladian** (hypothesis of Theorem 4 (d) for the
rotation sectors in Corollary 6), Raikovich, Mák, Czabán, Gilyén, arXiv:2610.06818 (version dated
November 3, 2026, sha256 164d57ba…), pp.27, 48, 54. For a continuous `f` with the KMS relation,
`β, σ > 0` and `n ≥ 2`, `L_{F,σ}` maps `R_n` into `R_n` and `R_n^⊥` into `R_n^⊥`. -/
theorem oft_Rn_invariance (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (hs : 0 < s) (n : ℕ) (hn : 2 ≤ n) :
    (∀ X ∈ Rn n, LF β s f n X ∈ Rn n) ∧
      (∀ X ∈ hsPerp (Rn n), LF β s f n X ∈ hsPerp (Rn n)) := by sorry

end MFHeisGibbs
