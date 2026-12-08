-- Prove2me | Theorems.hex_5a.hex_84.Thm_BPQMLDPC_corollary_31
-- name    : BPQMLDPC.corollary_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:27.147172+00:00
-- url     : https://prove2.me/theorems/5a8441a4-4fdc-58b3-bf38-449744eb9ab9
-- title:
--   Corollary 31 — $\mathbb P\{P(C_N,W)>\varepsilon\}\to0$ for every $\varepsilon>0$
-- statement:
--   Under the hypotheses of Theorem 30 ($q$ prime, $3\le d_v<d_c$, $\tau>1/\log(d_v-1)$, $\ell(N)=\lfloor\tau\log\log N\rfloor$, $W\in\mathrm{Reg}_{\rm BPQM}(d_v,d_c)$, the decoder of Section 4 with any choice of outgoing edges and decoding order), the conditional block-error probability of a code drawn from the regular ensemble tends to zero in probability: for every $\varepsilon>0$,
--   $$\lim_{N\to\infty}\mathbb P\{P(C_N,W)>\varepsilon\}=0.$$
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
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Corollary 31, p. 30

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

/-- arXiv:2609.05857v2, Corollary 31, p. 30: under the assumptions of Theorem 30, the conditional
block-error probability of a code sampled from the regular ensemble converges to zero in
probability: for every `ε > 0`, `lim_{N→∞} P{P(C_N, W) > ε} = 0`. -/
theorem corollary_31 {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 3 ≤ dv) (hdc : dv < dc)
    (τ : ℝ) (hτ : 1 / Real.log ((dv : ℝ) - 1) < τ) (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam)
    (hreg : RegBPQM dv dc (canonState lam))
    (out : (N : ℕ) → RegSample N dv dc → Fin N → Fin dv)
    (ord : (N : ℕ) → RegSample N dv dc → Equiv.Perm (Fin N)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => regProb (q := q) (fun σ a =>
        ε < condBlockErr lam (regTanner σ) a (depthLL τ N) (out N σ) (ord N σ)))
      (admFilter dv dc) (𝓝 0) := by sorry

end BPQMLDPC
