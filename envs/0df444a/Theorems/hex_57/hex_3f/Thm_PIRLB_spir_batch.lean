-- Prove2me | Theorems.hex_57.hex_3f.Thm_PIRLB_spir_batch
-- name    : PIRLB.spir_batch
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:55:16.953868+00:00
-- url     : https://prove2.me/theorems/573fa7cc-40d9-54cf-b6de-41e112e76898
-- title:
--   Batch SPIR supports at most $s$ queries
-- statement:
--   Let $n \ge 2$ and $s < k \le n$, and let $\varepsilon > 2^{s-k}$. There is no $k$-batch symmetric PIR with preprocessing and an $s$-bit client state whose client is deterministic in the online phase, that is $\varepsilon$-correct, perfectly private and perfectly data private:
--
--   $$
--   \varepsilon \le 2^{s-k} \quad\text{for every such scheme.}
--   $$
--
--   Here privacy and data privacy are required against adversaries with any number of oracle queries.
--
--   So symmetric PIR with an $s$-bit state and no public-key cryptography online supports at most $s$ queries per offline phase, however much communication it uses.
--
--   **Formalization Note** The argument samples the online transcript without knowing the batch or the database and then replays the client; this needs the client's online coins to be reproducible, which is why the online client is deterministic (its randomness may sit in the state). The case $n = k = 1$ is excluded because the statement fails there: with a single possible batch, data privacy says nothing.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem spir_batch {n k s : ℕ} (hn : 2 ≤ n) (hsk : s < k) (hkn : k ≤ n) (ε : ℝ)
    (hε : (2 : ℝ) ^ ((s : ℤ) - k) < ε) (P : SPIR n k s) (hdet : Subsingleton P.ΩC)
    (hcor : P.Correct ε) (hpriv : ∀ q, P.Private 0 q) (hdata : ∀ q, P.DataPrivate 0 q) :
    False := by
  sorry

end PIRLB
