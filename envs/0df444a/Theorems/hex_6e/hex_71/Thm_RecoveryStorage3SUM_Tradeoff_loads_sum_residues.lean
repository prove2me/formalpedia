-- Prove2me | Theorems.hex_6e.hex_71.Thm_RecoveryStorage3SUM_Tradeoff_loads_sum_residues
-- name    : RecoveryStorage3SUM.Tradeoff.loads_sum_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:58:50.892235+00:00
-- url     : https://prove2.me/theorems/6e71b57a-80f0-5b81-991d-2c15bfc48cef
-- title:
--   Section 4.1: $\sum_{r\in[p]}d_{i,r}=\#\{\text{unmarked pairs of }A_i\times B\}\le|A_i||B|$
-- statement:
--   The loads of one part, summed over the residues, count its unmarked pairs, from Section 4.1 (definition of $G^{(k)}_i$ and Figure 4), p.10.
--
--   Let $A_i,B,C^\star\subseteq\mathbb Z$ be finite and let $p$ be a positive integer. For $r\in[p]$ let
--
--   $$d_{i,r}=\bigl|\{(a,b)\in A_i\times B:\ a+b\notin C^\star,\ a+b\equiv r\ (\mathrm{mod}\ p)\}\bigr| .$$
--
--   Then
--
--   $$\sum_{r\in[p]}d_{i,r}=\bigl|\{(a,b)\in A_i\times B:\ a+b\notin C^\star\}\bigr|\le|A_i|\,|B| .$$
--
--   For every residue $r\in[p]$, the preimage of $r$ under the padded map $G^{(k)}_i$ is $M_r\cap(A^{(k)}_i\times B)$, of size $d_{i,r}$. The identity shows that these residue preimages partition the unmarked pairs of $A_i\times B$. There are at most $|A_i||B|=n^2/L\le p$ of them, while the marked pairs and the dummies are diverted to the labels $[p,2p)$ (Figure 4).
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 ('Note that for every residue r in [p], the preimage of r is exactly M_r ∩ (A_i^(k) × B), whose size is d_{i,r}') and Figure 4, p.10; loads d_{i,r}^(k), Section 3.1, p.7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.10 (the preimage of a residue `r` under `G_i` has size `d_{i,r}`): summed
over the residues `r ∈ [p]`, the loads `d_{i,r}` count the unmarked pairs of `A_i × B` exactly
once, so `∑_r d_{i,r} = |{(a,b) ∈ A_i × B : a + b ∉ C⋆}| ≤ |A_i| |B|`. -/
theorem loads_sum_residues (Ai B Cs : Finset ℤ) (p : ℤ) (hp : 0 < p) :
    ∑ r ∈ Finset.Ico 0 p, ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card =
      ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs)).card ∧
    ((Ai ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs)).card ≤ Ai.card * B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
