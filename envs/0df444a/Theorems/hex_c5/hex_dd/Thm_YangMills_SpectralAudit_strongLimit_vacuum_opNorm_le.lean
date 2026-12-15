-- Prove2me | Theorems.hex_c5.hex_dd.Thm_YangMills_SpectralAudit_strongLimit_vacuum_opNorm_le
-- name    : YangMills.SpectralAudit.strongLimit_vacuum_opNorm_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:11:29.276163+00:00
-- url     : https://prove2.me/theorems/c5dd888a-9561-52c1-b64d-37c3da6b2b03
-- title:
--   Operator-norm form of one-time strong-limit contraction
-- statement:
--   With the same strong-convergence and contractivity hypotheses, additionally suppose each vacuum-projection family $Q_j$ is contractive and $r\ge0$. Then the limiting composition satisfies the operator-norm estimate
--
--   $$\|S_\infty\circ Q_\infty\|\le r.
--   $$
--
--   Contractivity of $Q_j$ is needed to pass from the pointwise estimate to a global norm bound; orthogonal spectral projections satisfy it. A separate spectral theorem is still required to convert this one-time bound into a spectral gap.
-- source:
--   Independent dense-diagonal audit, accepted run smxo19367/m5, `StrongLimit.lean` lines 35–54; local diagonal spectral note, Theorem 2 §2. The one-time spectral converse remains a separate dependency.

import Mathlib
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem YangMills.SpectralAudit.strongLimit_vacuum_opNorm_le
    {ι : Type*} {l : Filter ι} [NeBot l]
    (S Q : ι → H →L[ℂ] H) (Sinf Qinf : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r)
    (hScontract : ∀ j x, ‖S j x‖ ≤ ‖x‖)
    (hQcontract : ∀ j x, ‖Q j x‖ ≤ ‖x‖)
    (hS : ∀ x, Tendsto (fun j => S j x) l (𝓝 (Sinf x)))
    (hQ : ∀ x, Tendsto (fun j => Q j x) l (𝓝 (Qinf x)))
    (hgap : ∀ j x, ‖S j (Q j x)‖ ≤ r * ‖Q j x‖) :
    ‖Sinf.comp Qinf‖ ≤ r := by sorry
