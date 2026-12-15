-- Prove2me | Theorems.hex_a1.hex_d2.Thm_ModiDiscord_cq_path_connected
-- name    : ModiDiscord.cq_path_connected
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:22.815983+00:00
-- url     : https://prove2.me/theorems/a1d2a6bb-4987-51a3-a30e-1260d235e231
-- title:
--   Sec. IV.A.3 — the set $C_A$ of states classical with respect to $A$ is path-connected
-- statement:
--   For nonzero finite dimensions $d_A,d_B$, the set $C_A$ of classical-quantum density matrices on $A\otimes B$ (Eq. (73)) is path-connected.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems (standing assumption: nonzero dimension, p. 3) → [Nonempty A] [Nonempty B]; reason: with a zero-dimensional factor there is no state and the empty set is not path-connected; the paper's systems are nonzero
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.A.3 (path-connectedness of C_A), p. 26

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **`C_A` is path-connected** (Modi et al., arXiv:1112.6238v3, Sec. IV.A.3, p. 26). For nonzero
finite dimensions, the set `C_A` of states classical with respect to `A` (classical-quantum
density matrices, Eq. (73)) is path-connected. -/
theorem cq_path_connected {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] :
    IsPathConnected {χ : Matrix (A × B) (A × B) ℂ |
      QAlgorithms.IsDensityMatrix χ ∧ NoLocalBroadcast.Broadcast.IsClassicalQuantum χ} := by sorry

end ModiDiscord
