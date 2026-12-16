-- Prove2me | Theorems.hex_52.hex_e7.Thm_PerfCompQPS_k_props
-- name    : PerfCompQPS.k_props
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:06.190704+00:00
-- url     : https://prove2.me/theorems/52e75fd2-8563-5fac-9ec8-1bf57fce2ef4
-- title:
--   Properties of K: yes (‖M‖ ≥ 1 − 1/(2d)) → some valid label gives ker K ≠ {0}; no (M ⪯ I/(2d)) → every valid label gives σ_min(K) ≥ 1/16
-- statement:
--   Let $V$ be a verifier over $\mathcal G$ with $w$ proof qubits, $h$ Hadamard gates and acceptance operator $M$; set $d:=w+3$ and $\ell:=(h+1)d+1$; a label $(z,m)$ is valid when $2^{hd+2}\le m<2^\ell$, and $K=K(z,m)=\alpha(I-M)^d(I-\beta(I+M)^d|z\rangle\langle z|)$ with $\alpha=m/2^{k+1}$, $\beta=2^{hd}/m$.
--   - (Yes) If $\|M\|\ge1-\frac1{2d}$, some valid label $(z,m)$ gives $\ker K\neq\{0\}$.
--   - (No) If $M\preceq\frac I{2d}$, every valid label gives $\sigma_{\min}(K)\ge\frac1{16}$, i.e. $\|Kv\|^2\ge\|v\|^2/256$ for every $v$.
--
--   Differences from the source:
--   - encoding: ‖M‖ ≥ 1 − 1/(2d) and M ⪯ I/(2d) → the published AcceptsSomeProof (1 − 1/(2d)) and AcceptsAllProofsAtMost (1/(2d)) of V; reason: for the PSD matrix M, ‖M‖ = λmax(M) = max over states of Tr(Mρ), and M ⪯ tI iff Tr(Mρ) ≤ t for every state
--   - encoding: σ_min(K) ≥ 1/16 → ‖Kv‖² ≥ ‖v‖²/256 for every vector v; reason: σ_min(K) = min over unit v of ‖Kv‖
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Properties of K (Section 5.1, PDF 18), p. 18

import Definitions.hex_15.hex_b1.Def_PerfCompQPS_KMatrix

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Section 5.1 (pp. 18-19), the properties of `K` with `d := w + 3`. Yes: if `‖M‖ ≥ 1 − 1/(2d)`, some
valid label `(z, m)` gives `ker K ≠ {0}`. No: if `M ⪯ I/(2d)`, every valid label gives
`σ_min(K) ≥ 1/16`, that is `‖Kv‖² ≥ ‖v‖²/256` for every vector `v`. -/
theorem k_props (V : Verifier Gq) :
    (V.AcceptsSomeProof (1 - 1 / (2 * ((V.proofQubits + 3 : ℕ) : ℝ))) →
      ∃ (z : V.Proof) (m : ℕ),
        2 ^ (hadamardCount V.gates * (V.proofQubits + 3) + 2) ≤ m ∧
        m < 2 ^ ((hadamardCount V.gates + 1) * (V.proofQubits + 3) + 1) ∧
        ∃ v : V.Proof → ℂ, v ≠ 0 ∧
          Kmat V.acceptanceOperator (V.proofQubits + 3) (alphaOf m)
            (betaOf (hadamardCount V.gates) (V.proofQubits + 3) m) z *ᵥ v = 0) ∧
    (V.AcceptsAllProofsAtMost (1 / (2 * ((V.proofQubits + 3 : ℕ) : ℝ))) →
      ∀ (z : V.Proof) (m : ℕ),
        2 ^ (hadamardCount V.gates * (V.proofQubits + 3) + 2) ≤ m →
        m < 2 ^ ((hadamardCount V.gates + 1) * (V.proofQubits + 3) + 1) →
        ∀ v : V.Proof → ℂ,
          (1 / 256 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤
            ∑ i, ‖(Kmat V.acceptanceOperator (V.proofQubits + 3) (alphaOf m)
              (betaOf (hadamardCount V.gates) (V.proofQubits + 3) m) z *ᵥ v) i‖ ^ 2) := by sorry

end PerfCompQPS
