-- Prove2me | Theorems.hex_a8.hex_df.Thm_ForcedGapPS_Methods_forced_run_flip
-- name    : ForcedGapPS.Methods.forced_run_flip
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.836805+00:00
-- url     : https://prove2.me/theorems/a8df3c0a-7c8f-5b8a-99d8-83dc3013162b
-- title:
--   Methods, Forced gap post-selection (PDF 3) — a converged forced run flips the $i$-th logical bit
-- statement:
--   Fix any decoder that either returns a valid correction or gives up. Let $(H,A,p)$ be a decoding problem and $\sigma$ a syndrome, suppose the baseline run converged to $e^{(0)}$ with $L^{(0)}=A\cdot e^{(0)}$, and suppose the $i$-th forced run, i.e. the decoder on $(H^{(i)},A,p,\sigma^{(i)})$ with $\sigma^{(i)}=(\sigma,1\oplus L^{(0)}_i)$, converged to $e^{(i)}$. Then
--   $$H\cdot e^{(i)}=\sigma\qquad\text{and}\qquad \big(A\cdot e^{(i)}\big)_i\ne L^{(0)}_i,$$
--   that is, $e^{(i)}$ is a correction for the original syndrome whose $i$-th observable has the complementary outcome.
--
--   Differences from the source:
--   - reading: "running the decoder on the modified decoding instance (H^(i), A, p, σ^(i)) defined previously", where σ^(i) appended 1 − λ*_i, and "complementary logical outcome compared to L" → σ^(i) = (σ, 1 ⊕ L^(0)_i) and the comparison is with L^(0); reason: the same sentence requires the i-th bit of L^(i) to differ from that of L^(0), and Fig. 1 (PDF 4) sets σ^(i) ← (σ, 1 ⊕ L^(0)_i); λ* is not available to the practical decoder
--   - encoding: a decoder that operates on arbitrary decoding instances (H, A, p, σ) and either returns a valid correction or gives up → a structure Decoder N K: a function from instances with N faults and K observables (any number of detectors) to Option (𝔽₂^N), with the hypothesis that a returned e satisfies H·e = σ; the statement quantifies over every such decoder; reason: the runs used by the strategy all have N faults and K observables; one correction per run, as in the Methods
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Forced gap post-selection, PDF 3 (forced runs flip the i-th logical bit)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Forced gap post-selection (arXiv:2605.20346v2, PDF 3). For every decoder, if the
baseline run converged to `e^(0)` and the `i`-th forced run converged to `e^(i)`, then `e^(i)` is
consistent with the original syndrome, `H·e^(i) = σ`, and the `i`-th bit of `L^(i) = A·e^(i)`
differs from the `i`-th bit of `L^(0) = A·e^(0)`. -/
theorem forced_run_flip {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (e0 : Fin N → ZMod 2) (h0 : dec.baseline D σ = some e0) (i : Fin K)
    (e : Fin N → ZMod 2) (hi : dec.forcedRun D σ e0 i = some e) :
    D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i ≠ (D.A *ᵥ e0) i := by sorry

end ForcedGapPS.Methods
