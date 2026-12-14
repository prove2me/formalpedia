-- Prove2me | Theorems.hex_4d.hex_6c.Thm_SymBreakQGT_lemma_A_1
-- name    : SymBreakQGT.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:00:23.917349+00:00
-- url     : https://prove2.me/theorems/4d6c5252-248e-590b-8c5d-1cf096458d98
-- title:
--   Lemma A.1 — monotonicity of the f_q quadratic form ‖A‖²_{f_q,ρ} ≥ ‖ℰ(A)‖²_{f_q,ℰ(ρ)} for A ∈ Ran 𝕁^{f_q}_ρ, any rank
-- statement:
--   **Lemma A.1** (arXiv:2609.11926v3, SM p. 6). Let `ρ` be a quantum state (of any rank), `ℰ` a
--   quantum channel and `ρ' = ℰ(ρ)`. If `A ∈ Ran 𝕁^{f_q}_ρ`, `𝕁^{f_q}_ρ(B) = qρB + (1 − q)Bρ`, then
--   `‖A‖²_{f_q,ρ} ≥ ‖ℰ(A)‖²_{f_q,ℰ(ρ)}`, the norms taken with the Moore–Penrose convention (A.10).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
--   - encoding: Moore–Penrose quadratic form (A.9)-(A.10) in an eigenbasis of ρ → fqForm in Mathlib's eigenvector basis; reason: the value ⟨A, (J^{f_q}_ρ)⁺B⟩ does not depend on the basis
--   - encoding: A ∈ Ran 𝕁^{f_q}_ρ → ∃ B, A = qρB + (1−q)Bρ; reason: (A.47)
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma A.1, SM p. 6 (PDF 16)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma A.1** (arXiv:2609.11926v3, SM p. 6). Let `ρ` be a quantum state (of any rank), `ℰ` a
quantum channel and `ρ' = ℰ(ρ)`. If `A ∈ Ran 𝕁^{f_q}_ρ`, `𝕁^{f_q}_ρ(B) = qρB + (1 − q)Bρ`, then
`‖A‖²_{f_q,ρ} ≥ ‖ℰ(A)‖²_{f_q,ℰ(ρ)}`, the norms taken with the Moore–Penrose convention (A.10). -/
theorem lemma_A_1 {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Matrix d d ℂ) (hρ : IsState ρ)
    (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hℰ : WildeQIT.EntBreaking.IsQuantumChannel ℰ)
    (A : Matrix d d ℂ) (hA : ∃ B : Matrix d d ℂ, A = (q : ℂ) • (ρ * B) + ((1 - q : ℝ) : ℂ) • (B * ρ)) :
    (fqForm q (ℰ ρ) (ℰ A) (ℰ A)).re ≤ (fqForm q ρ A A).re := by sorry

end SymBreakQGT
