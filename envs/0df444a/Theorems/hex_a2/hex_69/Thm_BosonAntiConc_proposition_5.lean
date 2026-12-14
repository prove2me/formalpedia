-- Prove2me | Theorems.hex_a2.hex_69.Thm_BosonAntiConc_proposition_5
-- name    : BosonAntiConc.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:24.000477+00:00
-- url     : https://prove2.me/theorems/a2692cc8-7f84-5d23-8eae-c10885699401
-- title:
--   Proposition 5 — $W_k=\mathrm{Ker}(L_k)\oplus R_k(W_{k-1})$, an $\omega_k$-invariant orthogonal decomposition
-- statement:
--   For every $k\ge1$, $W_k$ decomposes under the representation $\omega_k$ of $U(m)$ as
--   $$W_k=\mathrm{Ker}(L_k)\oplus R_k(W_{k-1}):$$
--
--   1. $\mathrm{Ker}(L_k)$ is the Hilbert–Schmidt orthogonal complement of the range $R_k(W_{k-1})$ in $W_k$;
--   2. in particular the two subspaces are complementary;
--   3. both $\mathrm{Ker}(L_k)$ and $R_k(W_{k-1})$ are invariant under $\omega_k(U)$ for every $U\in U(m)$.
--
--   This is the recursive step that peels off the top component $\lambda_k^{(k)}$ in the ladder analysis.
--
--   **Formalization Note** `lowerMap m k` and `raiseMap m k` are the paper's $L_{k+1}$ and $R_{k+1}$. The orthogonal complement is taken in $\ell^2(\Phi\times\Phi)$, i.e. for the Hilbert–Schmidt inner product.
--
--   Differences from the source:
--   - encoding: for all k ≥ 0 → k ≥ 1 via lowerMap m k = L_{k+1}, raiseMap m k = R_{k+1}; reason: at k = 0, L_0 = 0 and R_0 = 0, so the statement reads W_0 = W_0 ⊕ {0} with no content
--   - reading: W_k decomposes under ω_k as Ker(L_k) ⊕ R_k(W_{k−1}) → Hilbert–Schmidt orthogonal complements, complementary, both ω_k-invariant; reason: the proof uses Ker(L) ⊕ Im(L†) (Eq. (B92)) and Lemma 3 for invariance
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: all objects are trivial at m = 0; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section B 3, Proposition 5, p. 23 (proof Eq. (B92))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 5** (arXiv:2604.14323v1, Proposition 5, p. 23). For every `k ≥ 1`, `W_k`
decomposes under `ω_k` as `W_k = Ker(L_k) ⊕ R_k(W_{k−1})`: the kernel of `L_k` and the range of
`R_k` are orthogonal complements of each other for the Hilbert–Schmidt inner product (in particular
complementary subspaces), and both are invariant under `ω_k(U)` for every `U ∈ U(m)`.
(`lowerMap m k`, `raiseMap m k` are the paper's `L_{k+1}`, `R_{k+1}`.) -/
theorem proposition_5 (m k : ℕ) :
    (LinearMap.ker (lowerMap m k)).map (hsEquiv m (k + 1)).toLinearMap =
      ((LinearMap.range (raiseMap m k)).map (hsEquiv m (k + 1)).toLinearMap)ᗮ ∧
    IsCompl (LinearMap.ker (lowerMap m k)) (LinearMap.range (raiseMap m k)) ∧
    IsInvariant (omegaU m (k + 1)) (LinearMap.ker (lowerMap m k)) ∧
    IsInvariant (omegaU m (k + 1)) (LinearMap.range (raiseMap m k)) := by sorry

end BosonAntiConc
