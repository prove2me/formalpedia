-- Prove2me | Theorems.hex_55.hex_19.Thm_ShiAuthentication_BA_bb_of_ba
-- name    : ShiAuthentication.BA.bb_of_ba
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:46.862638+00:00
-- url     : https://prove2.me/theorems/55190fb8-83a7-5b2c-99e5-69724d6c2ed6
-- title:
--   The BA-to-broadcast reduction
-- statement:
--   If Byzantine agreement is possible on the authentication graph $G$ with fault bound $t$ (in a given knowledge setting), then for every designated sender $S$, Byzantine broadcast from $S$ is possible on $G$ with fault bound $t$ in the same setting:
--
--   $$
--   \mathrm{BAPossible}(\mathrm{mode},t,G)\;\Longrightarrow\;\mathrm{BB}(G,S,t).
--   $$
--
--   The reduction: in a first round the sender sends its input bit to every party; each party then runs the BA protocol (shifted by one round) on the bit it received, using $0$ for an invalid or missing message, while the sender uses its own input. Agreement of BA gives consistency, and when the sender is honest all honest BA inputs equal its bit, so BA validity gives broadcast validity. The round bound grows by one.
--
--   Combined with Lemma 4.2 this yields the necessity of the three-set condition in Main Theorem 1.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/203.pdf, §4.1.1, p. 18 ("from Lemma 4.2 and the BA-to-broadcast reduction"), §2.1.1, p. 7, and the proof of Corollary 4.7, p. 22

import Definitions.hex_9f.hex_12.Def_ShiAuthentication_BA_Execution

set_option autoImplicit false

namespace ShiAuthentication.BA

theorem bb_of_ba (n t : ℕ) (G : AuthGraph n) (mode : Knowledge) (h : BAPossible mode t G)
    (S : Fin n) : BBPossible mode t G S := by sorry

end ShiAuthentication.BA
