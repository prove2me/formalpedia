-- Prove2me | Theorems.hex_65.hex_0a.Thm_BPQMLDPC_lemma_33
-- name    : BPQMLDPC.lemma_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:20.590178+00:00
-- url     : https://prove2.me/theorems/650a20cf-2976-51fb-ad0f-1c94b81cca57
-- title:
--   Lemma 33 — change of measure to the root-perspective tree, factor $\exp(C'M_\ell^2/N)$ (corrected: excludes $d_{v,\max}=d_{c,\max}=2$)
-- statement:
--   Let $L,P$ be finitely supported node-perspective degree distributions, not both of maximal degree $2$. There are constants $C,C'\ge0$ such that
--   1. every depth-$\ell$ neighbourhood of every graph of $E_N(L,P)$ exposes at most $M_\ell:=C\alpha_{\max}^\ell$ sockets; and
--   2. for every prime $q$ and every depth function $\ell(N)$ with $M_{\ell(N)}=o(N)$, for all sufficiently large admissible $N$, every choice of outgoing edges and every nonnegative functional $\varphi$ of a depth-$\ell$ degree tree and its coefficient trajectory,
--   $$\mathbb E_{C_N,I}\big[1\{I\in G_\ell\}\varphi(N_\ell(I))\big]\le\exp\Big(C'\frac{M_\ell^2}{N}\Big)\,\mathbb E_{D^r_\ell}\mathbb E_{A^r_\ell\mid D^r_\ell}\big[\varphi(D^r_\ell,A^r_\ell)\big]\qquad(26),$$
--   with $I$ uniform on $[N]$ independent of $C_N\sim E_N(L,P)$ and $D^r_\ell$ the root-perspective degree tree (root degree $\sim L$, other degrees $\sim\eta,\gamma$).
--
--   Differences from the source:
--   - correction: there are constants C_{L,P}, C'_{L,P} < ∞ with exposed sockets ≤ C_{L,P} α_max^ℓ, for every L, P → the hypothesis ¬(d_{v,max} = 2 ∧ d_{c,max} = 2) is added; reason: for d_{v,max} = d_{c,max} = 2 one has α_max = 1, the graphs of E_N(L, P) include long cycles or paths (e.g. L(x) = P(x) = x²: a single cycle through all N variable nodes is a matching of positive probability), and the depth-ℓ neighbourhood then exposes 4ℓ + 2 sockets for ℓ < N/2, so no constant bounds it by C·1^ℓ; the proof's estimate Σ_{r<ℓ} α^r ≤ α^ℓ/(α − 1) (p. 27) needs α ≥ 2. Excluded: exactly the ensembles with d_{v,max} = d_{c,max} = 2 (when the product (d_{v,max} − 1)(d_{c,max} − 1) is 0 the neighbourhoods are bounded and the lemma holds). See DISPROOF.md
--   - reading: whenever M_ℓ = o(N), Eq. (26) holds → for every ℓ(·) with C α_max^{ℓ(N)} = o(N): eventually along admissible N, uniformly in φ ≥ 0 and in the choice of outgoing edges; reason: the proof's ratio bound 1 + C M_ℓ/N needs M_ℓ ≤ c N, which holds for large N
--   - encoding: I uniform on [N], independent of C_N → (1/N) Σ_i inside the ensemble average; reason: same expectation
--   - generalization: the neighbourhood of I with its fixed outgoing edge → every choice rule of outgoing edges as a function of the sampled graph; reason: the paper fixes one edge per node as in Section 4; each choice is an instance
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 33, p. 34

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

open Classical in
/-- arXiv:2609.05857v2, Lemma 33, p. 34: for the irregular ensemble `E_N(L, P)` there are constants
`C_{L,P}, C'_{L,P} < ∞` such that every depth-`ℓ` neighbourhood exposes at most
`M_ℓ = C_{L,P} α_max^ℓ` sockets, and, whenever `M_{ℓ(N)} = o(N)`, for all large admissible `N` every
nonnegative functional `φ` of a depth-`ℓ` degree tree and its coefficient trajectory satisfies
`E_{C_N, I}[1{I ∈ G_ℓ} φ(N_ℓ(I))] ≤ exp(C'_{L,P} M_ℓ²/N) E_{D^r_ℓ} E_{A^r_ℓ|D^r_ℓ}[φ(D^r_ℓ, A^r_ℓ)]`
(Eq. (26)), `I` uniform on `[N]`, independent of `C_N`.

Corrected statement: the hypothesis `hα` excludes the boundary case `d_{v,max} = d_{c,max} = 2`
(`α_max = 1`), in which depth-`ℓ` neighbourhoods are paths exposing a number of sockets that grows
linearly in `ℓ`, so no constant `C_{L,P}` with `M_ℓ = C_{L,P} · 1^ℓ` exists. -/
theorem lemma_33 (L P : ℕ →₀ ℝ) (hL : IsDegDist L) (hP : IsDegDist P)
    (hα : ¬ (maxDeg L = 2 ∧ maxDeg P = 2)) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧
      (∀ (N : ℕ) (d : DegAssign L P N) (σ : IrrMatch d) (ℓ : ℕ) (e : (irrTanner d σ).VSock),
        (exposedSockets (irrTanner d σ) ℓ e : ℝ) ≤ C * alphaMax L P ^ ℓ) ∧
      ∀ (q : ℕ) [NeZero q], q.Prime → ∀ ℓ : ℕ → ℕ,
        (fun N : ℕ => C * alphaMax L P ^ ℓ N) =o[atTop] (fun N : ℕ => (N : ℝ)) →
        ∀ᶠ N in admFilterIrr L P,
          ∀ (out : (d : DegAssign L P N) → IrrMatch d → (i : Fin N) → Fin (d.1.1 i).val)
            (φ : (D : DTree (ℓ N)) → TrajD q (ℓ N) D → ℝ), (∀ D a, 0 ≤ φ D a) →
            irrAvg (q := q) (fun d σ a => (N : ℝ)⁻¹ * ∑ i : Fin N,
                if i ∈ goodSet (irrTanner d σ) (ℓ N) (out d σ) then
                  φ (degTree (irrTanner d σ) (ℓ N) ⟨i, out d σ i⟩)
                    (trajOf (irrTanner d σ) a (ℓ N) ⟨i, out d σ i⟩)
                else 0) ≤
              Real.exp (C' * (C * alphaMax L P ^ ℓ N) ^ 2 / N) *
                treeExp q L (edgeDist L) (edgeDist P) (ℓ N) φ := by sorry

end BPQMLDPC
