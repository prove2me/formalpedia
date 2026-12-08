-- Prove2me | Theorems.hex_b4.hex_1e.Thm_ManyBodyChirality_gauss_sum_mirror
-- name    : ManyBodyChirality.gauss_sum_mirror
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:29.748518+00:00
-- url     : https://prove2.me/theorems/b41eb29f-f086-57fb-86a4-7862c25c9328
-- title:
--   Gauss sums and mirror invariance of $\mathbb Z_d^{(k)}$ (App. A.2.1)
-- statement:
--   Let $G_d^{(k)}=d^{-1/2}\sum_{j=1}^{d}\omega^{kj^2}$, $\omega=e^{2\pi i/d}$; for odd $d$ it equals $e^{2\pi ic_-/8}$, which defines the chiral central charge $c_-$ modulo 8 (eqs. (228), (230)).
--
--   1. If $d$ is odd, $k$ is coprime to $d$ and $\mathcal A_d^{(k)}\simeq\mathcal A_d^{(-k)}$, then $G_d^{(k)}\in\{1,-1\}$, i.e. $c_-\equiv0\pmod4$ (eq. (229)).
--   2. For odd $d$: $G_d^{(1)}=1$ if $d\equiv1\pmod4$ and $G_d^{(1)}=i$ if $d\equiv3\pmod4$ (eqs. (231)–(232)).
--   3. For an odd prime $p\equiv3\pmod4$ and $m\ge1$: $G_{p^{2m}}^{(1)}=1$ ($c_-\equiv0\bmod8$), yet $\mathcal A_{p^{2m}}^{(1)}\not\simeq\mathcal A_{p^{2m}}^{(-1)}$.
--
--   So vanishing chiral central charge does not imply mirror invariance: the $\mathbb Z_{p^2}^{(1)}$ theories are chiral in the sense of Theorem 2 with $c_-\equiv0$.
--
--   Differences from the source:
--   - encoding: statements about $c_-$ modulo 4 and 8 → statements about $G_d^{(k)}$ ($c_-\equiv0\bmod4\iff G=\pm1$, $c_-\equiv0\bmod8\iff G=1$, $c_-\equiv2\bmod8\iff G=i$); reason: eq. (228) defines $c_-$ modulo 8 by $e^{2\pi ic_-/8}=G$
--   - reading: eq. (229) for abelian modular anyon theories → clause 1 for the theories $\mathbb Z_d^{(k)}$ with $d$ odd and $k$ coprime to $d$; reason: these are the modular theories of Appendix A.2.1, where eq. (230) identifies the Gauss sum with $G_d^{(k)}$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 63–64, Appendix A.2.1, eqs. (228)–(232)

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

namespace ManyBodyChirality

/-- **Gauss sums and mirror invariance** (arXiv:2606.20472v1, Appendix A.2.1, eqs. (229)–(232),
p. 63). With `G_d^{(k)} = d^{-1/2} ∑_{j=1}^{d} ω_d^{k j²}`:
1. for odd `d` and `k` coprime to `d`, if `A_d^{(k)} ≃ A_d^{(-k)}` then `G_d^{(k)} ∈ {1, -1}`
   (`c₋ ≡ 0 mod 4`);
2. for odd `d`, `G_d^{(1)} = 1` if `d ≡ 1 (mod 4)` and `G_d^{(1)} = i` if `d ≡ 3 (mod 4)`;
3. for an odd prime `p ≡ 3 (mod 4)` and `m ≥ 1`, `G_{p^{2m}}^{(1)} = 1` (`c₋ ≡ 0 mod 8`) while
   `A_{p^{2m}}^{(1)} ≄ A_{p^{2m}}^{(-1)}`. -/
theorem gauss_sum_mirror :
    (∀ (d : ℕ) (k : ℤ), Odd d → Int.gcd k d = 1 → (Zkd d k).Iso (Zkd d (-k)) →
        gaussSum d k = 1 ∨ gaussSum d k = -1) ∧
    (∀ d : ℕ, Odd d →
        (d % 4 = 1 → gaussSum d 1 = 1) ∧ (d % 4 = 3 → gaussSum d 1 = Complex.I)) ∧
    (∀ p m : ℕ, p.Prime → p % 4 = 3 → 1 ≤ m →
        gaussSum (p ^ (2 * m)) 1 = 1 ∧ ¬ (Zkd (p ^ (2 * m)) 1).Iso (Zkd (p ^ (2 * m)) (-1))) := by sorry

end ManyBodyChirality
