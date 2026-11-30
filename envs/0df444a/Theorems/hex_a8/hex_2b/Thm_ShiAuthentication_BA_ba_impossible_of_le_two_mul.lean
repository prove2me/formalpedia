-- Prove2me | Theorems.hex_a8.hex_2b.Thm_ShiAuthentication_BA_ba_impossible_of_le_two_mul
-- name    : ShiAuthentication.BA.ba_impossible_of_le_two_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:44.900272+00:00
-- url     : https://prove2.me/theorems/a82ba880-c235-549d-94ed-5e85e52c69e6
-- title:
--   Byzantine agreement is impossible when $n\le 2t$
-- statement:
--   Let $n$ parties with fault bound $t$ satisfy $t<n\le 2t$. Then for every authentication graph $G$ (even the complete PKI) and in both knowledge settings, **no** deterministic protocol solves Byzantine agreement with any public finite round bound:
--
--   $$
--   \neg\,\mathrm{BAPossible}(\mathrm{mode},t,G).
--   $$
--
--   This is the standard honest-majority bound, proved in the mission's execution model (idealized Dolev–Yao signatures, static rushing adversary). Split the parties into two sets $X,Y$ of size at most $t$, give $X$ input $0$ and $Y$ input $1$, and consider the all-honest execution. The same trace is an admissible execution when $Y$ is corrupted (the adversary simply runs $Y$'s honest code with $Y$'s own signing capabilities), when $X$ is corrupted, and when nobody is corrupted; validity in the first two forces $X$ to output $0$ and $Y$ to output $1$, contradicting agreement in the third.
--
--   It supplies the case $n\le 2t$ of Main Theorem 1.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/203.pdf, Theorem 4.1, p. 17 (last sentence: "For n ≤ 2t, BA is impossible"); Main Theorem 2, p. 3

import Definitions.hex_9f.hex_12.Def_ShiAuthentication_BA_Execution

set_option autoImplicit false

namespace ShiAuthentication.BA

theorem ba_impossible_of_le_two_mul (n t : ℕ) (ht : t < n) (h2t : n ≤ 2 * t) (G : AuthGraph n)
    (mode : Knowledge) : ¬ BAPossible mode t G := by sorry

end ShiAuthentication.BA
