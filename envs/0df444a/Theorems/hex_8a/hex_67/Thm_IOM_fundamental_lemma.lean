-- Prove2me | Theorems.hex_8a.hex_67.Thm_IOM_fundamental_lemma
-- name    : IOM.fundamental_lemma
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:13:27.183668+00:00
-- url     : https://prove2.me/theorems/8a67e693-616e-4330-82a1-520651d4d9c5
-- title:
--   Bellare–Rogaway, Lemma 2 (6) — the fundamental lemma of game playing, adversary-output form
-- statement:
--   Let a game $G$ be given by an initial distribution $\mu_G$ on a state space $S$ and an oracle $O_G$ that, in state $s$ and on query $x$, returns a reply and a new state drawn from a distribution $O_G(s, x)$; likewise $H = (\mu_H, O_H)$ on the same states, queries and replies. Let $\mathsf{bad} : S \to \{\mathsf{false}, \mathsf{true}\}$ be a flag. Suppose $G$ and $H$ agree until $\mathsf{bad}$ is set: $\mu_G(s) = \mu_H(s)$ for every state with $\mathsf{bad}(s) = \mathsf{false}$; $O_G(s, x)$ and $O_H(s, x)$ give the same probability to every outcome $(r, s')$ with $\mathsf{bad}(s) = \mathsf{bad}(s') = \mathsf{false}$; and once set, the flag stays set: from a state with $\mathsf{bad}(s) = \mathsf{true}$, every possible outcome of either oracle has $\mathsf{bad}(s') = \mathsf{true}$. Then for every adversary $A$ (an interaction tree, every path of which is finite, that queries, draws random numbers and outputs a bit),
--   $$\Pr[A^G \Rightarrow 1] - \Pr[A^H \Rightarrow 1] \le \Pr[A^G \text{ sets } \mathsf{bad}] \quad\text{and}\quad \Pr[A^G \text{ sets } \mathsf{bad}] = \Pr[A^H \text{ sets } \mathsf{bad}],$$
--   where $A^G$ is $A$ run against $O_G$ from a state drawn from $\mu_G$, and "$A^G$ sets $\mathsf{bad}$" means the final state has $\mathsf{bad} = \mathsf{true}$.
--
--   **Formalization note.** This is the lemma's inequality (6), for the adversarial advantage, together with the remark that the bad-probability may be taken in either game (p. 12, "either game will do"). Identical-until-bad is stated as the semantic condition above rather than as Bellare–Rogaway's syntactic condition on the games' code (p. 11: identical-until-bad “is a purely “syntactic” requirement”); the condition that bad, once set, stays set excludes games that reset the flag, which Iwata–Ohashi–Minematsu's Games $G_0$ and $G_1$ never do. The games here have no Finalize procedure and no game output, so the lemma's game-output inequalities (7) and (9) are not stated, nor is its three-game form (8); Iwata–Ohashi–Minematsu use only (6) and the either-game remark, which together give (8) for two games.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 22, eq. (24), the fundamental lemma of game playing [11], external: Bellare, M., Rogaway, P., The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs, in: Advances in Cryptology – EUROCRYPT 2006, Lecture Notes in Computer Science 4004, Springer, 2006, 409–426, https://doi.org/10.1007/11761679_25 (full version: IACR ePrint 2004/331, https://eprint.iacr.org/2004/331, whose page numbers are cited), Lemma 2, p. 12

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem fundamental_lemma {Q R S : Type} (bad : S → Bool) (μG μH : PMF S)
    (OG OH : S → Q → PMF (R × S))
    (hμ : ∀ s, bad s = false → μG s = μH s)
    (hO : ∀ s x r s', bad s = false → bad s' = false → OG s x (r, s') = OH s x (r, s'))
    (hG : ∀ s x r s', bad s = true → (r, s') ∈ (OG s x).support → bad s' = true)
    (hH : ∀ s x r s', bad s = true → (r, s') ∈ (OH s x).support → bad s' = true)
    (A : OracleAdv Q R) :
    prOne ((μG.bind fun s => A.runState OG s).map Prod.fst) -
        prOne ((μH.bind fun s => A.runState OH s).map Prod.fst) ≤
      ((μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true}).toReal ∧
    (μG.bind fun s => A.runState OG s).toOuterMeasure {z | bad z.2 = true} =
      (μH.bind fun s => A.runState OH s).toOuterMeasure {z | bad z.2 = true} := by sorry

end IOM
