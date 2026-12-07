-- Prove2me | Theorems.hex_8f.hex_1d.Thm_BosonicChannelCLT_Main_corollary_2
-- name    : BosonicChannelCLT.Main.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:02.962641+00:00
-- url     : https://prove2.me/theorems/8f1df744-0458-599f-8409-809aba7f11eb
-- title:
--   Corollary 2 — uncertainty relation $Y+i\Omega\ge iX\Omega X^\top$ for every channel
-- statement:
--   Let $\mathcal N$ be a centered single-mode channel that satisfies the hypotheses of Theorem 1, and let $X$, $Y$ be the matrices of Eq. (13). Then
--   $$Y+i\Omega\ \ge\ iX\Omega X^\top,$$
--   in the sense that $Y+i\Omega-iX\Omega X^\top$ is a positive semidefinite $2\times2$ complex matrix.
--
--   This uncertainty relation holds for every physical bosonic channel, Gaussian or not. It is the physicality condition of the channel's Gaussification.
--
--   **Formalization Note** The Gaussian-channel predicate of the mission does not contain this inequality, so the corollary is not a consequence of a definition.
--
--   Differences from the source:
--   - encoding: Y + iΩ ≥ iXΩXᵀ → (Y + iΩ − iXΩXᵀ) positive semidefinite as a complex matrix; reason: definition of the matrix order
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Corollary 2, p. 5

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Corollary 2** (arXiv:2605.16782v1, Corollary 2, p. 5). Every channel satisfying the
hypotheses of Theorem 1 satisfies the uncertainty relation `Y + iΩ ≥ iXΩXᵀ` for the matrices
`X`, `Y` of Eq. (13) (as `2 × 2` complex matrices, `≥` the positive semidefinite order). -/
theorem corollary_2 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (hN : CLTHypotheses N) :
    ((gaussY N).map (fun r : ℝ => (r : ℂ)) + Complex.I • Omega.map (fun r : ℝ => (r : ℂ)) -
      Complex.I • (gaussX N * Omega * (gaussX N).transpose).map (fun r : ℝ => (r : ℂ))).PosSemidef := by sorry

end BosonicChannelCLT.Main
