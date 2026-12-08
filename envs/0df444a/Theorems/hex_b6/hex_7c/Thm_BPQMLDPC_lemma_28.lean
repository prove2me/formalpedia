-- Prove2me | Theorems.hex_b6.hex_7c.Thm_BPQMLDPC_lemma_28
-- name    : BPQMLDPC.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:50.193613+00:00
-- url     : https://prove2.me/theorems/b67c5ff6-28b0-5d45-b74e-25ff098b88ae
-- title:
--   Lemma 28 — $\mathbb E|B_{\ell(N)}|=O(\alpha^{2\ell(N)})$ with a constant depending only on $d_v,d_c$
-- statement:
--   Let $2\le d_v<d_c$ and $\alpha=(d_v-1)(d_c-1)$. There is a constant $\kappa>0$, depending only on $d_v$ and $d_c$, such that for every prime $q$ and every depth function $\ell(N)$ with $\alpha^{\ell(N)}=o(N)$: for all sufficiently large admissible $N$ and every choice of outgoing edges,
--   $$\mathbb E|B_{\ell(N)}|\le\kappa\,\alpha^{2\ell(N)},$$
--   the expectation over the random regular ensemble. Moreover (Eq. (20), the explicit form proved on p. 27), with $\xi=d_v+\frac{d_v^2(d_c-1)+d_vd_c}{\alpha-1}$ and $\kappa=2\xi^2/d_v$: for every prime $q$, every $N$, $\ell$ and choice of outgoing edges with $\xi\alpha^\ell\le Nd_v/2$,
--   $$\mathbb E|B_\ell|\le\kappa\,\alpha^{2\ell}.$$
--
--   Differences from the source:
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - reading: lim_{N→∞} → limit along the admissible blocklengths {N : d_c ∣ N d_v} (`admFilter`); reason: m = N d_v/d_c check nodes exist only there (p. 19)
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
--   - encoding: E|B_{ℓ(N)}| = O(α^{2ℓ(N)}) with the implicit constant depending only on d_v, d_c and independent of N and ℓ(N) → ∃ κ > 0 chosen before q and ℓ(·), with the bound for all large admissible N; reason: the quantifier order the lemma states; q does not affect B_ℓ
--   - generalization: Lemma 28 states E|B_{ℓ(N)}| = O(α^{2ℓ(N)}); the explicit bound (20) is proved on p. 27 → a second clause states Eq. (20): E|B_ℓ| ≤ (2ξ²/d_v) α^{2ℓ} with ξ = d_v + (d_v²(d_c − 1) + d_v d_c)/(α − 1), for every N, ℓ with ξ α^ℓ ≤ N d_v/2; reason: the explicit non-asymptotic form the proof establishes (source atom lem-28.explicit); the first clause is the lemma as printed
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 28, p. 26

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 28, pp. 26–27: for the `(d_v, d_c)`-regular ensemble with `d_v ≥ 2`
and `α = (d_v − 1)(d_c − 1)`:
(1) (Eq. (19)) there is a constant `κ` depending only on `d_v, d_c` such that for every depth
function `ℓ(N)` with `α^{ℓ(N)} = o(N)`, `E|B_{ℓ(N)}| ≤ κ α^{2ℓ(N)}` for all large admissible `N`,
whatever the choice of outgoing edges;
(2) (Eq. (20), the explicit form proved on p. 27) with `ξ = d_v + (d_v²(d_c − 1) + d_v d_c)/(α − 1)`
and `κ = 2ξ²/d_v`, for every `N`, `ℓ` and choice of outgoing edges with `ξ α^ℓ ≤ N d_v / 2`,
`E|B_ℓ| ≤ κ α^{2ℓ}`. -/
theorem lemma_28 {dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : dv < dc) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ (q : ℕ) [NeZero q], q.Prime → ∀ ℓ : ℕ → ℕ,
      (fun N : ℕ => (((dv : ℝ) - 1) * ((dc : ℝ) - 1)) ^ ℓ N) =o[atTop] (fun N : ℕ => (N : ℝ)) →
      ∀ᶠ N in admFilter dv dc, ∀ out : RegSample N dv dc → Fin N → Fin dv,
        regAvg (q := q) (fun σ _ => ((badSet (regTanner σ) (ℓ N) (out σ)).card : ℝ)) ≤
          κ * (((dv : ℝ) - 1) * ((dc : ℝ) - 1)) ^ (2 * ℓ N)) ∧
    (let α : ℝ := ((dv : ℝ) - 1) * ((dc : ℝ) - 1)
     let ξ : ℝ := (dv : ℝ) + ((dv : ℝ) ^ 2 * ((dc : ℝ) - 1) + (dv : ℝ) * (dc : ℝ)) / (α - 1)
     ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (N ℓ : ℕ) (out : RegSample N dv dc → Fin N → Fin dv),
       ξ * α ^ ℓ ≤ (N : ℝ) * (dv : ℝ) / 2 →
         regAvg (q := q) (fun σ _ => ((badSet (regTanner σ) ℓ (out σ)).card : ℝ)) ≤
           (2 * ξ ^ 2 / (dv : ℝ)) * α ^ (2 * ℓ)) := by sorry

end BPQMLDPC
