-- Prove2me | Theorems.hex_c7.hex_c2.Thm_PIRLB_spir_randomness
-- name    : PIRLB.spir_randomness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:55:38.817301+00:00
-- url     : https://prove2.me/theorems/c7c2b258-889d-5164-ae3e-7fe876fc16fa
-- title:
--   SPIR needs $k$ bits of shared server randomness
-- statement:
--   Let $k < n$. There is no $k$-batch symmetric PIR with preprocessing that is perfectly correct, perfectly private and perfectly data private, against adversaries with any number of oracle queries, while the server's random string $R$ shared between the offline and online phases takes fewer than $2^k$ values:
--
--   $$
--   H(\mathbf R) = \log_2 |\Omega_R| \;\ge\; k \quad\text{for every such scheme.}
--   $$
--
--   So a server that answers $k$ queries online without public-key cryptography must carry at least $k$ bits of randomness from the offline phase.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem spir_randomness {n k s : ℕ} (hkn : k < n) (P : SPIR n k s)
    (hR : Fintype.card P.ΩR < 2 ^ k)
    (hcor : P.Correct 1) (hpriv : ∀ q, P.Private 0 q) (hdata : ∀ q, P.DataPrivate 0 q) :
    False := by
  sorry

end PIRLB
