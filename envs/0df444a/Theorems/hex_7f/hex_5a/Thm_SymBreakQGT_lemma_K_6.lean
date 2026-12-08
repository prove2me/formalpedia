-- Prove2me | Theorems.hex_7f.hex_5a.Thm_SymBreakQGT_lemma_K_6
-- name    : SymBreakQGT.lemma_K_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:52.572691+00:00
-- url     : https://prove2.me/theorems/7f5aa5df-396f-59cb-b966-49670ec863f4
-- title:
--   Lemma K.6 — trace-norm continuity of Gaussian shifts ‖Φ_X − Φ_Y‖₁ ≤ 2√(1 − e^{−‖X−Y‖²}) ≤ 2‖X−Y‖
-- statement:
--   **Lemma K.6** (trace-norm continuity of Gaussian shifts; arXiv:2609.11926v3, SM p. 99). For any
--   `X, Y ∈ K_hor`, `‖Φ_X − Φ_Y‖₁ ≤ 2√(1 − e^{−‖X−Y‖²}) ≤ 2‖X − Y‖` (K.28).
--
--   Differences from the source:
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma K.6, SM p. 99 (PDF 109)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma K.6** (trace-norm continuity of Gaussian shifts; arXiv:2609.11926v3, SM p. 99). For any
`X, Y ∈ K_hor`, `‖Φ_X − Φ_Y‖₁ ≤ 2√(1 − e^{−‖X−Y‖²}) ≤ 2‖X − Y‖` (K.28). -/
theorem lemma_K_6 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) (x y : JMode μ → ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (PhiZ μ x - PhiZ μ y) ≤
        ENNReal.ofReal (2 * Real.sqrt (1 - Real.exp (-(khorNorm (x - y) ^ 2)))) ∧
      2 * Real.sqrt (1 - Real.exp (-(khorNorm (x - y) ^ 2))) ≤ 2 * khorNorm (x - y) := by sorry

end SymBreakQGT
