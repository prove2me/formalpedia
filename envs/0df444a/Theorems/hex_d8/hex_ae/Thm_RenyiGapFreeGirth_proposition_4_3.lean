-- Prove2me | Theorems.hex_d8.hex_ae.Thm_RenyiGapFreeGirth_proposition_4_3
-- name    : RenyiGapFreeGirth.proposition_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:34.999326+00:00
-- url     : https://prove2.me/theorems/d8aeab19-d26b-5d81-9648-d678fa8cc2b4
-- title:
--   Proposition 4.3 (Exact unfiltered Bell profile): $\lambda(Z_0)=v_{\gamma,K}^{\otimes r}$, $\mathrm{rank}\,Z_0=M_{\gamma,K}^r$
-- statement:
--   Let $k\ge1,\gamma\ge2,r\ge1$. If the real orthogonal representation $\pi:G\to O(n)$ satisfies the four-letter condition (62), then $\lambda(Z_0)=v_{\gamma,K}^{\otimes r}$ and $\mathrm{rank}\,Z_0=M_{\gamma,K}^r$ (63), where $Z_0=\Phi_0^{\otimes2}(\Omega_n)$: the $D^2$ eigenvalues of $Z_0$, with multiplicity, are the $K^{2r}$ entries of $v_{\gamma,K}^{\otimes r}$ (zeros included).
--
--   Differences from the source:
--   - encoding: λ(Z_0) = v_{γ,K}^{⊗r} (eigenvalue vector equals a vector) → equality of the multiset of eigenvalues of Z_0 with the multiset of entries of v^{⊗r}; reason: eigenvalue vectors are defined up to order; both have D² = K^{2r} entries
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 4.3, p. 16

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 4.3 (Exact unfiltered Bell profile)**, arXiv:2610.06533v1, p. 16.
If the real orthogonal representation `π : G → O(n)` satisfies the four-letter condition (62), then
`λ(Z₀) = v_{γ,K}^{⊗r}` and `rank Z₀ = M_{γ,K}^r` (63), where `Z₀ = Φ₀^{⊗2}(Ωₙ)`, `Φ₀ = Φ_{Iₙ}`.
The spectral identity is the equality of the multiset of the `D²` eigenvalues of `Z₀` with the
multiset of the `K^{2r}` entries of `v_{γ,K}^{⊗r}` (zeros included). -/
theorem proposition_4_3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k γ r : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) (hr : 1 ≤ r)
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) :
    Multiset.map (spec (Zout (brOf π) 1)) Finset.univ.val =
        Multiset.map (vecPow (vProf k γ) r) Finset.univ.val ∧
      (Zout (brOf π) 1).rank = MProf k γ ^ r := by sorry

end RenyiGapFreeGirth
