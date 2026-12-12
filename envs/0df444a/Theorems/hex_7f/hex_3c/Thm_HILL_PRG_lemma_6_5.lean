-- Prove2me | Theorems.hex_7f.hex_3c.Thm_HILL_PRG_lemma_6_5
-- name    : HILL.PRG.lemma_6_5
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T22:46:03.774151+00:00
-- url     : https://prove2.me/theorems/7f3cde82-a509-55b4-8e0e-7e24598fb537
-- title:
--   Lemma 6.5 — the nonstraightforward hybrid
-- statement:
--   Assume the setting of Corollary 6.6: $f$ is one-way, $k_n\ge125n^3$ is a P-time parameter, and $h$, $h'$ are universal with the lengths of (6.2) and (6.7). Let $\mathcal D$ and $\mathcal E$ be the laws of (6.8) and the comparison law, and let $\mathcal T$, $f'$, $W$, $R$, $Y$, $\beta$ be as in Lemma 6.1. If a PPT adversary $A$, given advice $m_n$, distinguishes $\mathcal D$ from $\mathcal E$ with non-negligible advantage $\delta_n$, then there is a PPT oracle machine $M(A)$, with polynomially bounded integer advice, that distinguishes
--
--   $$
--   \langle f'(W,R),\ \tilde X\odot Y,\ Y\rangle\quad\text{and}\quad\langle f'(W,R),\ \beta,\ Y\rangle
--   $$
--
--   with non-negligible advantage. In the paper the advantage is at least $\delta_n/(16k_n)$.
--
--   The proof (pp. 1388–1392) is the paper's "most technically involved". Phase 1 builds coupled samplable hybrids $D^{(j)}$ and $E^{(j)}$, choosing each position $j$ as the best of $\mu=64n^2/\tau$ uniform samples $\langle\hat x,\hat i\rangle$ according to estimated advantages. Phase 2 plants the challenge at a random position. Facts (a) and (b) use Lemma 4.8 (leftover hash) and $1/n\le p_n\le1-1/n$.
--
--   **Formalization Note** This is the qualitative form: "not negligible" in, "not computationally indistinguishable with some polynomial advice" out. The advice lets $M(A)$ use $m_n$, the sign of the advantage, and an approximation of $p_n$ to inverse-polynomial precision (the paper's remark on p. 1392 that a good approximation of $p_n$ suffices). The Lemma 6.1 laws are written inline exactly as in `HILL.PRG.lemma_6_1`.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, pp. 1387–1392, Lemma 6.5 and its proof; https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions

namespace HILL.PRG

/-- Lemma 6.5 (qualitative form): a distinguisher for 𝒟 and ℰ that is not negligible yields
a distinguisher, with polynomial advice, for the hidden bit of Lemma 6.1. -/
theorem lemma_6_5 (F : FunEns) (hf : ∀ n, F.t n = n) (hOWF : IsOWF F)
    (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (hk : ∀ n, 1 ≤ n → 125 * n ^ 3 ≤ k n)
    (h hp : HashFamily) (hh : h.IsUniversal) (hhp : hp.IsUniversal)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (A : Adv)
    (hA : ¬ Negligible (fun n => advantage A n (m64 F k) (outLen64 F h hp n (k n))
      (binaryLawD64 F h hp n (k n)) (binaryLawE64 F h hp n (k n) (m64 F k n)))) :
    ∃ a : ℕ → ℕ, IsPoly a ∧ ¬ CompIndist a (fun n => F.ℓ n + h.outLen n + n + h.keyLen n + 1 + n)
      (fun n => lawOn ((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n)
        (fun z => padTo (F.f 0 n z.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.2 z.1.1.1).take (z.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.2 ++ z.1.2 ++ ip z.1.1.1 z.2 :: z.2))
      (fun n => lawOn (((T64 F n ×ˢ cube (h.keyLen n)) ×ˢ cube n) ×ˢ
          (Finset.univ : Finset Bool))
        (fun z => padTo (F.f 0 n z.1.1.1.1) (F.ℓ n) ++
          padTo ((h.eval n z.1.1.2 z.1.1.1.1).take (z.1.1.1.2.val + Nat.clog 2 (2 * n)))
            (h.outLen n) ++
          indexBits z.1.1.1.2 ++ z.1.1.2 ++ z.2 :: z.1.2)) := by sorry

end HILL.PRG
