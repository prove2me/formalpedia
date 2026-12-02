-- Prove2me | Theorems.hex_81.hex_3d.Thm_CityDMO_receiver_private
-- name    : CityDMO.receiver_private
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:16:40.15405+00:00
-- url     : https://prove2.me/theorems/813dc044-b044-537c-af3f-f960b7f8b2d7
-- title:
--   Receiver privacy of the DMO oblivious transfer by a hybrid reduction
-- statement:
--   For every PIR $P$, every number of runs $k$ and every distinguisher $D$ of receiver messages,
--   $$\mathrm{advR}(D)\le\sum_{t<k}\mathrm{advPIR}\big(\mathrm{red}(D,t)\big),$$
--   where $\mathrm{red}(D,t)$ is the fixed hybrid reduction from the definition.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Definitions.hex_7c.hex_d6.Def_CityDMO

namespace CityDMO

/-- **Receiver privacy by a fixed hybrid reduction.** For every distinguisher `D` of the
receiver's messages for `σ = false` and `σ = true`, its advantage is at most the sum over runs
`t` of the PIR privacy advantages of the fixed reductions `red P D t`. -/
theorem receiver_private {n ℓ k : ℕ} (P : PIR n ℓ) (D : Dist (Fin k → P.Q × (Fin n × Fin n))) :
    advR P D ≤ ∑ t : Fin k, advPIR P (red P D t) := by sorry

end CityDMO
