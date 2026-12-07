-- Prove2me | Theorems.hex_b4.hex_a9.Thm_ForcedGapPS_Methods_linear_solve
-- name    : ForcedGapPS.Methods.linear_solve
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:37.886428+00:00
-- url     : https://prove2.me/theorems/b4a91dad-b37d-503c-af9b-60ec83433a3c
-- title:
--   Footnote 3 (PDF 3) — $H\cdot e=\sigma$ is solvable when $H$ has full row rank or $\sigma$ is a syndrome of the model
-- statement:
--   Let $H\in\mathbb F_2^{M\times N}$ and $\sigma\in\mathbb F_2^M$. If either
--
--   1. $H$ has full row rank over $\mathbb F_2$ ($\operatorname{rank}H=M$), or
--   2. the syndrome is not inconsistent with the decoding problem model, i.e. $\sigma=H\cdot f$ for some fault configuration $f\in\mathbb F_2^N$,
--
--   then there is a correction $e\in\mathbb F_2^N$ with $H\cdot e=\sigma$.
--
--   This is the fallback after an un-converged decode: a correction consistent with the syndrome always exists under either assumption and can be found by linear algebra.
--
--   Differences from the source:
--   - reading: "the real noise that generated the syndrome is not inconsistent with the decoding problem model" → σ = H·f for some f ∈ 𝔽₂^N; reason: a decoding instance of the model is a syndrome σ = H·f of a fault configuration f (PDF 2)
--   - reading: "H·e = σ can be solved with linear algebra" → there exists e with H·e = σ; reason: the claim is solvability; no algorithm or running time is asserted
--   - reading: "H has full row rank" → Matrix.rank H = M over 𝔽₂ = ZMod 2; reason: the rows of H are linearly independent over 𝔽₂
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Footnote 3, PDF 3 (H·e = σ solvable by linear algebra)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

namespace ForcedGapPS.Methods

/-- Footnote 3 (arXiv:2605.20346v2, PDF 3). For a parity-check matrix `H ∈ 𝔽₂^{M×N}` and a syndrome
`σ ∈ 𝔽₂^M`, the system `H·e = σ` has a solution `e ∈ 𝔽₂^N` if either `H` has full row rank
(`rank H = M`), or the syndrome is consistent with the decoding problem model, i.e. `σ = H·f` for
some fault configuration `f ∈ 𝔽₂^N`. -/
theorem linear_solve {M N : ℕ} (H : Matrix (Fin M) (Fin N) (ZMod 2)) (σ : Fin M → ZMod 2)
    (h : H.rank = M ∨ ∃ f : Fin N → ZMod 2, H *ᵥ f = σ) :
    ∃ e : Fin N → ZMod 2, H *ᵥ e = σ := by sorry

end ForcedGapPS.Methods
