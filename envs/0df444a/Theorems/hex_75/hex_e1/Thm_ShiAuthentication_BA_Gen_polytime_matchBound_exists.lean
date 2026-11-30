-- Prove2me | Theorems.hex_75.hex_e1.Thm_ShiAuthentication_BA_Gen_polytime_matchBound_exists
-- name    : ShiAuthentication.BA.Gen.polytime_matchBound_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:12.911267+00:00
-- url     : https://prove2.me/theorems/75e1e692-1403-568f-bb95-60ccb9fab7a9
-- title:
--   A matching functional between $\nu$ and $\tau$ for which $\Pi_{\mathrm{BA}}$ has polynomial local computation
-- statement:
--   There is a functional $\mathrm{mm}$ on finite edge sets with $\nu(E)\le\mathrm{mm}(E)\le\tau(E)$ for all $E$ (`MatchBound mm`) such that the phase-king protocol $\Pi_{\mathrm{BA}}$ with output rule $|\mathrm{Supp}_p|-\mathrm{mm}(\Gamma_p)\ge n-t$ has polynomial local computation in the sense of the mission (`PolyTimeLocal`): a single Mathlib multi-stack Turing machine computes, from the bounded channel prefixes of a party's raw view, the party's evaluated outgoing messages and its decision, in time polynomial in the input length.
--
--   A natural choice is half the maximum matching number of the bipartite double cover of $E$ (the fractional matching number), computable by augmenting paths; the source uses $\nu$ itself. Together with the correctness theorem for all such $\mathrm{mm}$ this gives the protocol part of Main Theorem 1.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/203.pdf, Theorem 4.6, p. 21 ("polynomial local computation"; proof p. 22: "checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_15.hex_28.Def_ShiAuthentication_BA_Generic

set_option autoImplicit false

namespace ShiAuthentication.BA.Gen

theorem polytime_matchBound_exists :
    ∃ mm : Finset (ℕ × ℕ) → ℕ, MatchBound mm ∧ PolyTimeLocal (PiBA mm) := by sorry

end ShiAuthentication.BA.Gen
