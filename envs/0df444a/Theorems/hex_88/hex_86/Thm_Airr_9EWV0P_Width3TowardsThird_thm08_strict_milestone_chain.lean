-- Prove2me | Theorems.hex_88.hex_86.Thm_Airr_9EWV0P_Width3TowardsThird_thm08_strict_milestone_chain
-- name    : Airr_9EWV0P.Width3TowardsThird.thm08_strict_milestone_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:22:49.865773+00:00
-- url     : https://prove2.me/theorems/8886622e-1242-5b4e-b435-201ef5bff5c1
-- title:
--   Thm08 strict milestone chain: Theorem 8: Strict ordering chain Kahn-Saks < BFT < Cycle #6 < Cycle #7 < 31/100 < 8/25 < 1/3
-- statement:
--   Theorem 8: Strict ordering chain Kahn-Saks < BFT < Cycle #6 < Cycle #7 < 31/100 < 8/25 < 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm08_strict_milestone_chain` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L160-L164

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm08_strict_milestone_chain :
    dKS < dBFTLo ∧ dBFTLo < dBFTHi ∧ dBFTHi < dC6CubicHi ∧
    dC6CubicHi < dC7Cert ∧ dC7Cert < dC7Deg9Hi ∧ dC7Deg9Hi < d31 ∧
    d31 < d32 ∧ d32 < dThird := by sorry
