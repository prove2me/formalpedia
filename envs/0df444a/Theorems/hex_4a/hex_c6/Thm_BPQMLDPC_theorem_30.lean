-- Prove2me | Theorems.hex_4a.hex_c6.Thm_BPQMLDPC_theorem_30
-- name    : BPQMLDPC.theorem_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:14.972073+00:00
-- url     : https://prove2.me/theorems/4ac67188-d98f-57c9-a53b-2a89cd2f5f33
-- title:
--   Theorem 30 — vanishing ensemble-average block-error probability of the two-stage BPQM decoder on random $(d_v,d_c)$-regular $q$-ary LDPC codes
-- statement:
--   Let $q$ be prime and $3\le d_v<d_c$. Consider the random $(d_v,d_c)$-regular $q$-ary LDPC ensemble (uniform socket matching, independent uniform nonzero edge coefficients) and the two-stage decoder of Section 4: BPQM at depth $\ell$ on the coordinates whose depth-$\ell$ neighbourhood is a tree, measured sequentially with the PGM and uncomputed, followed by erasure recovery of the remaining coordinates from the parity checks. Set $\ell(N)=\lfloor\tau\log\log N\rfloor$ with $\tau>1/\log(d_v-1)$. If the symmetric $q$-ary PSC $W$ lies in the BPQM success region $\mathrm{Reg}_{\rm BPQM}(d_v,d_c)$, then its ensemble-average block-error probability vanishes:
--   $$\lim_{N\to\infty}P_{\rm block}(N,W)=0,$$
--   the limit taken along the blocklengths $N$ with $d_c\mid Nd_v$, for every choice of the decoder's outgoing edges and decoding order.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: W a symmetric q-ary PSC → the canonical PSC `canonState λ` on ℂ^q for an admissible eigen list λ (λ_j ≥ 0, Σλ_j = q); reason: every symmetric PSC is isometrically equivalent to its canonical form (Lemma 7 of [18], p. 6), the decoder acts on canonical outputs (Section 3.3), and λ ranges over all eigen lists
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - reading: lim_{N→∞} → limit along the admissible blocklengths {N : d_c ∣ N d_v} (`admFilter`); reason: m = N d_v/d_c check nodes exist only there (p. 19)
--   - encoding: ℓ(N) = ⌊τ log log N⌋ → `depthLL τ N = ⌊τ · Real.log (Real.log N)⌋₊`; reason: natural logarithm as in the proof (p. 30); Nat.floor gives 0 where τ log log N < 0, which only affects finitely many N
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
--   - reading: P(C_N, W) = P{ĉ ≠ c | C_N} → 1 − 1{H_{B_ℓ} has full column rank}·Tr(K_c ρ_c K_c†), maximized over codewords c; reason: the decoder returns c exactly when every stage-1 estimate is correct and H_B c_B = −H_G ĉ_G has a unique solution (p. 20); a stage-2 system without a unique solution is counted as an error
--   - generalization: P(C_N, W) for the transmitted codeword (the same for every codeword, Section 4.4) → maximum over all codewords of C_N; reason: by codeword independence the maximum equals the value at any codeword, so the statement specializes to the source
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Theorem 30, p. 28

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

/-- arXiv:2609.05857v2, Theorem 30, p. 28: for the `(d_v, d_c)`-regular random q-ary LDPC ensemble
with `d_v ≥ 3`, depth `ℓ(N) = ⌊τ log log N⌋` with `τ > 1/log(d_v − 1)`, and the two-stage decoder of
Section 4, if `W ∈ Reg_BPQM(d_v, d_c)` then the ensemble-average block-error probability satisfies
`lim_{N→∞} P_block(N, W) = 0` (along the blocklengths with `d_c ∣ N d_v`), for every choice of the
decoder's outgoing edges and decoding order. -/
theorem theorem_30 {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 3 ≤ dv) (hdc : dv < dc)
    (τ : ℝ) (hτ : 1 / Real.log ((dv : ℝ) - 1) < τ) (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam)
    (hreg : RegBPQM dv dc (canonState lam))
    (out : (N : ℕ) → RegSample N dv dc → Fin N → Fin dv)
    (ord : (N : ℕ) → RegSample N dv dc → Equiv.Perm (Fin N)) :
    Tendsto (fun N => Pblock lam dv dc (depthLL τ N) N (out N) (ord N)) (admFilter dv dc)
      (𝓝 0) := by sorry

end BPQMLDPC
