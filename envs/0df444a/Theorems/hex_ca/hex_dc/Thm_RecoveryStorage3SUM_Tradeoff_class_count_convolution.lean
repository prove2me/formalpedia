-- Prove2me | Theorems.hex_ca.hex_dc.Thm_RecoveryStorage3SUM_Tradeoff_class_count_convolution
-- name    : RecoveryStorage3SUM.Tradeoff.class_count_convolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:52:52.642361+00:00
-- url     : https://prove2.me/theorems/cadcce4f-6d6b-5db7-ae33-76e48aa35f27
-- title:
--   Lemma 2.1: $|\{a+b\equiv r\}|=\sum_{u\in[p]}|A_u|\,|B_{(r-u)\bmod p}|$
-- statement:
--   Residue-class counts of a sumset as a cyclic convolution: the identity behind Lemma 2.1 (from [KPS25]), Section 2, p.6.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $p$ be a positive integer, and let $r\in\mathbb Z$. For $u\in[p]$ let $A_u=\{a\in A: a\equiv u\pmod p\}$ and $B_u=\{b\in B: b\equiv u\pmod p\}$. Then
--
--   $$\bigl|\{(a,b)\in A\times B:\ a+b\equiv r\ (\mathrm{mod}\ p)\}\bigr|=\sum_{u\in[p]}|A_u|\cdot|B_{(r-u)\bmod p}| .$$
--
--   The right side is the cyclic convolution, at $r$, of the residue-count vectors $(|A_u|)_{u\in[p]}$ and $(|B_v|)_{v\in[p]}$. Lemma 2.1 computes all $p$ residue-class counts of the multiset $A+B \bmod p$ in $O(n+p\log p)$ time by evaluating this convolution with one FFT. Section 3.3 applies it to $A'$, $B'$ to obtain $\mathrm{cong}(r)$ for all residues $r$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 2, Lemma 2.1 ([KPS25], Lem. 2.1: 'the p residue-class counts of the multiset A+B mod p can be computed in O(n + p log p) time'), p.6; Section 3.3 (cong_j(r) by Lemma 2.1), p.9

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 2.1, p.6 (content of the FFT computation): the residue-class count of the sumset is
a cyclic convolution of the residue counts of `A` and `B`:
`|{(a,b) ∈ A × B : a + b ≡ r (mod p)}| = ∑_{u ∈ [p]} |A_u| · |B_{(r-u) mod p}|`,
where `A_u = {a ∈ A : a mod p = u}`. -/
theorem class_count_convolution (A B : Finset ℤ) (p r : ℤ) (hp : 0 < p) :
    ((A ×ˢ B).filter (fun x => (x.1 + x.2) % p = r % p)).card =
      ∑ u ∈ Finset.Ico 0 p,
        (A.filter (fun a => a % p = u)).card * (B.filter (fun b => b % p = (r - u) % p)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
