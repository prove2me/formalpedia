-- Prove2me | Theorems.hex_62.hex_6e.Thm_PNPMission_sdp_compact_output_bits
-- name    : PNPMission.sdp_compact_output_bits
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:28.228243+00:00
-- url     : https://prove2.me/theorems/626e9742-7635-5b07-b6cc-945b778f3892
-- title:
--   Encoding size of the computable SDP solution is O(m² log m)
-- statement:
--   For every MAX NAE-3SAT instance $\Psi$ with $m$ clauses on distinct variables, the bit encoding `matBits` of the rational matrix `compactSdp` $\Psi$ has length at most $(3m)^2\,(4\ell+171)$, where $\ell$ is the number of binary digits of $m+1$. This bounds the output size, not the size of intermediate values or the running time.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpOutputRounding.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNP.Gadget PNP.Semantics PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem PNPMission.sdp_compact_output_bits {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    (matBits (compactSdp Ψ)).length ≤ (3*m)^2*(4*(Nat.digits 2 (m+1)).length+171) := by sorry
