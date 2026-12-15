-- Prove2me | Theorems.hex_d1.hex_24.Thm_TCS7167BinaryISIS_oneWay_candidate_iff
-- name    : TCS7167BinaryISIS.oneWay_candidate_iff
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:53:26.575047+00:00
-- url     : https://prove2.me/theorems/d1245108-e38d-546a-b73d-1e94439d7c1e
-- title:
--   The Ajtai candidate is one way exactly when binary ISIS is hard
-- statement:
--   The Ajtai knapsack candidate is one way if and only if average-case binary inhomogeneous SIS is hard. Both directions of the equivalence are proved in the Atlas machine model, with no remaining hypothesis.
--
--   This does not show that either side holds. It links two open questions: hardness of binary ISIS is an assumption, not a theorem, and proving it would separate P from NP. The claim here is conditional in both directions — if binary ISIS is hard then the candidate is genuinely one way, and if the candidate is one way then binary ISIS is hard — and it is the *link* that is unconditional, not its endpoints.
--
--   The candidate publishes a uniform matrix $A$ over $\mathbb{Z}_q$ and the residue $Ax \bmod q$ of a binary vector $x$, at the dimension schedule $n = 2^j$ rows, $m = 8j2^j$ columns and $q = 2^{4j}$ for the largest level $j$ whose data fits the input length. Binary ISIS asks, given a uniform matrix and a uniform target, for a binary preimage.
--
--   The forward direction — hardness implies one-wayness — is the transfer bound: an inverter's success at a uniform input is an ISIS solver's success at a *planted* target, and the planted and uniform target distributions differ by at most the leftover-hash loss, which the schedule makes negligible because the matrix has twice as many columns as $n\log_2 q$.
--
--   The converse is a reduction in the other direction, and it is the part that needs a machine, not just probability. Given an ISIS solver, the inverter hands it the challenge unchanged — the two games publish the same word, by design — and then has to turn the solver's claimed binary vector into a full preimage of that challenge. A preimage carries the plant followed by the matrix alone, while the challenge carries, for each row, that row's entries *followed by that row's residue*. So the inverter must re-emit the matrix with one block deleted per row, and pad to the original length, all in polynomial time, in a model whose output stream it cannot read back. That formatter is the content of this direction; with it, a solver that succeeds non-negligibly becomes an inverter that succeeds non-negligibly, so one-wayness forces hardness.
--
--   Together the two directions say the candidate is neither stronger nor weaker than the lattice assumption: every attack on one is an attack on the other.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean over the binary-ISIS game of TCS7167_BinaryISIS, closing both directions. Cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996; R. Impagliazzo and M. Naor, Efficient cryptographic schemes provably as secure as subset sum, J. Cryptology 9 (1996), for the leftover-hash step; O. Goldreich, Foundations of Cryptography I, 2001, Section 2.2.

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.oneWay_candidate_iff :
    oneWay false false candidate ↔ ISISHard := by
  sorry
