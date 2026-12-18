-- Prove2me | Theorems.hex_55.hex_a5.Thm_BPQMLDPC_codeword_independence
-- name    : BPQMLDPC.codeword_independence
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:39.471714+00:00
-- url     : https://prove2.me/theorems/55a51056-72c6-5b67-b5e7-2c724b9349e7
-- title:
--   Codeword independence — the two-stage decoder errs with the same probability for every transmitted codeword
-- statement:
--   Let $q$ be prime, $2\le d_v<d_c$, and fix a realized $(d_v,d_c)$-regular Tanner multigraph with nonzero coefficients, a depth $\ell$, outgoing edges, a decoding order for $G_\ell$ and the canonical PSC with an admissible eigen list. For any two codewords $c,c'$ of its code, the decoder of Section 4 has the same block-error probability:
--   $$1-1\{H_{B_\ell}\text{ full column rank}\}\operatorname{Tr}(K_c\rho_cK_c^\dagger)=1-1\{H_{B_\ell}\text{ full column rank}\}\operatorname{Tr}(K_{c'}\rho_{c'}K_{c'}^\dagger).$$
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: random (d_v, d_c)-regular ensemble → uniform average over socket bijections `(Σ _ : Fin N, Fin d_v) ≃ (Σ _ : Fin (N d_v / d_c), Fin d_c)` and independent uniform unit coefficients per edge; reason: the socket construction of p. 19
--   - reading: P(C_N, W) = P{ĉ ≠ c | C_N} → 1 − 1{H_{B_ℓ} has full column rank}·Tr(K_c ρ_c K_c†) for the transmitted codeword c; reason: the decoder returns c exactly when every stage-1 estimate is correct and H_B c_B = −H_G ĉ_G has a unique solution (p. 20); a stage-2 system without a unique solution is counted as an error
--   - generalization: the decoder fixes one outgoing edge e_i per variable node and an (arbitrary) order of G_ℓ → the statement holds for every choice rule `out`, `ord` given as functions of the Tanner graph (socket matching), separately for each N; reason: the paper leaves both choices free ('fix one outgoing edge', 'an arbitrary ordering', pp. 20, 29); each fixed choice is an instance
--   - encoding: the BPQM circuit and channel outputs of a symmetric q-ary PSC W → the circuit `bpqm λ` and the canonical states `canonState λ` of an admissible eigen list λ (λ_j ≥ 0, Σ λ_j = q); reason: Section 3.3 specifies every node unitary through eigen lists (pp. 14-15) and the decoder acts on canonical outputs; every symmetric PSC is isometrically equivalent to the canonical PSC of its eigen list (Lemma 7 of [18], p. 6)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 4.4, p. 21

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

/-- arXiv:2609.05857v2, Section 4.4, p. 21 (codeword independence): substituting the covariance
identities (16) and `W(c'_j) = U_{d_j} W(c_j) U_{d_j}†` into the sequential measurement probability,
the two-stage decoder has the same block-error probability for every transmitted codeword. Stated
for every realized `(d_v, d_c)`-regular Tanner multigraph with nonzero coefficients, depth, choice of
outgoing edges and decoding order. -/
theorem codeword_independence {q : ℕ} [NeZero q] (hq : q.Prime) {N dv dc : ℕ} (hdv : 2 ≤ dv)
    (hdc : dv < dc) (lam : ZMod q → ℝ) (hlam : IsEigenListVec lam) (σ : RegSample N dv dc)
    (a : RegCoef q N dv) (ℓ : ℕ) (out : Fin N → Fin dv) (ord : Equiv.Perm (Fin N))
    (c c' : Fin N → ZMod q) (hc : c ∈ codeOf (pcm (regTanner σ) a))
    (hc' : c' ∈ codeOf (pcm (regTanner σ) a)) :
    decErr lam (regTanner σ) a ℓ out ord c = decErr lam (regTanner σ) a ℓ out ord c' := by sorry

end BPQMLDPC
