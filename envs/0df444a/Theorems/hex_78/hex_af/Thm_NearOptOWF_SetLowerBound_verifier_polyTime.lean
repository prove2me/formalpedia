-- Prove2me | Theorems.hex_78.hex_af.Thm_NearOptOWF_SetLowerBound_verifier_polyTime
-- name    : NearOptOWF.SetLowerBound.verifier_polyTime
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T11:55:14.452409+00:00
-- url     : https://prove2.me/theorems/78af5c08-9c2a-57ad-971e-b43e9846b154
-- title:
--   Set lower-bound protocol — the verifier runs in time ε⁻²·poly on the one-tape-pair machine model
-- statement:
--   There are a constant $C$, one deterministic machine $M$ (`KarpLiptonOM.OracleTM`, run with the empty oracle) and a polynomial $p$ such that for every nmCAPP instance $I = (n, w, C_I, \beta, k)$, every coin string of length `numCoins I` and every list of at most one prover message, $M$ on the input tuple `(NmCAPPInst.enc I, coins, tup pms)` halts within
--   $$C\cdot\big((k+1)^2\,p(n+w+|C_I|+\mathrm{size}(\beta)) + 1\big)$$
--   steps with `stepOut I coins pms` on its work tape. Here $|C_I|$ is the number of gates and $\mathrm{size}(\beta)$ the binary length of $\beta$.
--
--   `stepOut` is the verifier of the Goldwasser–Sipser protocol with $t = 4k$ copies and $\ell = \mathrm{size}(\beta^{t}) + 2$ hash bits. With no prover message it outputs the tuple $([0], \text{coins})$, that is, it sends its $\ell\,(tn+1)$ coins. After one prover message $m$ it outputs $([1], [b])$, where $b$ says that $m$ consists of $t$ blocks $(x_j, u_j)$, each accepted by $C_I$, and that the affine map over $\mathrm{GF}(2)$ given by the coins sends $x_1\cdots x_t$ to $0$.
--
--   The statement asks only for this computation. The bound must hold for every instance and every length of the prover message, so the machine may not read more of the message than it needs, and it may use only linearly many passes over the coin string, whose length already grows like $k^2$.
--
--   This is the machine-programming half of the mission's `NearOptOWF.theorem_3_2` (the paper's Theorem 3.2, cited from Goldwasser–Sipser): "There is an Arthur-Merlin protocol for nmCAPP that runs in time $\epsilon^{-2}\cdot\mathrm{poly}(n)\cdot|C|$." The completeness and soundness analysis is proved separately in a reduction of that theorem to this statement.
-- source:
--   Ilango, Lombardi, Tu, Near-Optimal One-Way Functions, Direct Product Hardness and Hash Functions from iO and NP versus coNP, STOC 2027 submission (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1276.pdf), p. 8, Theorem 3.2, running time of the verifier.

import Definitions.hex_df.hex_5c.Def_NearOptOWF_SetLowerBound_stepOut
import Definitions.hex_7f.hex_a2.Def_NearOptOWF_NmCAPPInst_enc
import Definitions.hex_dd.hex_fc.Def_LaconicBarrier_RunsWithin

namespace NearOptOWF.SetLowerBound

theorem verifier_polyTime : ∃ (C : ℕ) (M : KarpLiptonOM.OracleTM) (p : Polynomial ℕ),
    ∀ (I : NearOptOWF.NmCAPPInst) (coins : List Bool) (pms : List (List Bool)),
      coins.length = numCoins I → pms.length ≤ 1 →
      LaconicBarrier.RunsWithin M (NearOptOWF.NmCAPPInst.enc I ++ [coins, QAdvFew.PoQOracle.tup pms])
        (stepOut I coins pms)
        (C * ((I.k + 1) ^ 2 * p.eval (I.n + I.w + I.C.gates.length + Nat.size I.β) + 1)) := by sorry

end NearOptOWF.SetLowerBound
