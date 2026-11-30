-- Prove2me | Theorems.hex_8e.hex_33.Thm_IOM_switching_lemma
-- name    : IOM.switching_lemma
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:00:44.782504+00:00
-- url     : https://prove2.me/theorems/8e33ad1e-d92f-49f6-9d19-4c84e995bc04
-- title:
--   Bellare–Rogaway, Lemma 1 — the PRP/PRF switching lemma
-- statement:
--   Let $n \ge 1$ and $q$ be natural numbers, and let $A$ be an adversary with oracle access to a function $\{0,1\}^n \to \{0,1\}^n$: an interaction tree, every path of which is finite, that may query, branch on the reply, draw random numbers, and output a bit, asking at most $q$ queries on every path whatever the replies. Let $\pi$ be a uniformly random permutation of $\{0,1\}^n$ and $\rho$ a uniformly random function $\{0,1\}^n \to \{0,1\}^n$. Then
--   $$|\Pr[A^\pi \Rightarrow 1] - \Pr[A^\rho \Rightarrow 1]| \le q(q-1)/2^{n+1}.$$
--   Here $\Pr[A^\pi \Rightarrow 1]$ is the probability, over $\pi$ and $A$'s own randomness, that $A$ outputs 1 when its queries are answered by $\pi$; likewise for $\rho$.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 22, eq. (23), the PRP/PRF switching lemma [11], external: Bellare, M., Rogaway, P., The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs, in: Advances in Cryptology – EUROCRYPT 2006, Lecture Notes in Computer Science 4004, Springer, 2006, 409–426, https://doi.org/10.1007/11761679_25 (full version: IACR ePrint 2004/331, https://eprint.iacr.org/2004/331, whose page numbers are cited), Lemma 1, p. 7

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem switching_lemma (n : ℕ) (hn : 1 ≤ n) (q : ℕ)
    (A : OracleAdv (BitVec n) (BitVec n))
    (hA : A.AllPaths (fun _ _ => True) (fun h => h.length ≤ q) []) :
    |prOne ((PMF.uniformOfFintype (Equiv.Perm (BitVec n))).bind fun π => A.run fun x => PMF.pure (π x)) -
        prOne ((PMF.uniformOfFintype (BitVec n → BitVec n)).bind fun ρ => A.run fun x => PMF.pure (ρ x))| ≤
      (q : ℝ) * (q - 1) / 2 ^ (n + 1) := by sorry

end IOM
