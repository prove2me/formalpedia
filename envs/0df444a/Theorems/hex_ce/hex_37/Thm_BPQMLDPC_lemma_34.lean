-- Prove2me | Theorems.hex_ce.hex_37.Thm_BPQMLDPC_lemma_34
-- name    : BPQMLDPC.lemma_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:25.237194+00:00
-- url     : https://prove2.me/theorems/ce379f2e-a6e7-5ee7-8ec9-030fa2ad5868
-- title:
--   Lemma 34 — $\mathbb E|B_\ell|\le C^{\rm bad}\alpha_{\max}^{2\ell}$ whenever $C\alpha_{\max}^\ell\le NL'(1)/2$
-- statement:
--   Let $L,P$ be finitely supported degree distributions and $C$ a constant such that every depth-$\ell$ neighbourhood of every graph of $E_N(L,P)$ exposes at most $C\alpha_{\max}^\ell$ sockets (Lemma 33, part 1). There is a constant $C^{\rm bad}\ge0$, independent of $N$ and $\ell$, such that for every prime $q$, every $N$, $\ell$ and choice of outgoing edges with $C\alpha_{\max}^\ell\le NL'(1)/2$,
--   $$\mathbb E_{E_N(L,P)}|B_\ell|\le C^{\rm bad}\alpha_{\max}^{2\ell}.$$
--
--   Differences from the source:
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - generalization: C_{L,P} as in Lemma 33 → every constant C satisfying the socket bound of Lemma 33 (1); reason: the proof uses only that bound (p. 34); the constant of Lemma 33 is one such C
--   - reading: C_{L,P} exists for every L, P → when d_{v,max} = d_{c,max} = 2 no such C exists and the statement is vacuous; reason: consequence of the correction recorded for Lemma 33
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 34, p. 34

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

/-- arXiv:2609.05857v2, Lemma 34, p. 34: with `C_{L,P}` a socket bound as in Lemma 33 (every
depth-`ℓ` neighbourhood exposes at most `C_{L,P} α_max^ℓ` sockets), there is a constant
`C^bad_{L,P} < ∞`, independent of `N` and `ℓ`, such that whenever `C_{L,P} α_max^ℓ ≤ N L′(1)/2`,
`E_{E_N(L,P)}|B_ℓ| ≤ C^bad_{L,P} α_max^{2ℓ}`, for every choice of outgoing edges. -/
theorem lemma_34 (L P : ℕ →₀ ℝ) (hL : IsDegDist L) (hP : IsDegDist P) (C : ℝ)
    (hC : ∀ (N : ℕ) (d : DegAssign L P N) (σ : IrrMatch d) (ℓ : ℕ) (e : (irrTanner d σ).VSock),
      (exposedSockets (irrTanner d σ) ℓ e : ℝ) ≤ C * alphaMax L P ^ ℓ) :
    ∃ Cbad : ℝ, 0 ≤ Cbad ∧ ∀ (q : ℕ) [NeZero q], q.Prime → ∀ (N ℓ : ℕ)
      (out : (d : DegAssign L P N) → IrrMatch d → (i : Fin N) → Fin (d.1.1 i).val),
      C * alphaMax L P ^ ℓ ≤ N * dist'1 L / 2 →
        irrAvg (q := q) (fun d σ _ => ((badSet (irrTanner d σ) ℓ (out d σ)).card : ℝ)) ≤
          Cbad * alphaMax L P ^ (2 * ℓ) := by sorry

end BPQMLDPC
