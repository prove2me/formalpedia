-- Prove2me | Theorems.hex_88.hex_d7.Thm_ContiguousCake597_Approximate_HD_lam_impl
-- name    : ContiguousCake597.Approximate.HD.lam_impl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:50.456526+00:00
-- url     : https://prove2.me/theorems/88d7f6a5-b106-4c5c-837b-deddc925d2cd
-- title:
--   Polynomial-time labelling program of the folded instance
-- statement:
--   There are a polynomial-time width map $s\mapsto 1^{n_b(s)}$ and a polynomial-time map $\Lambda$ on pairs $(s,b)$ with the following properties:
--   1. $n_b(s)\ge1$;
--   2. $|\Lambda(s,b)|=n_b(s)$ whenever $|b|=n_b(s)$;
--   3. for every valid End-of-Line instance $s=\mathrm{enc}(S)\,\mathrm{enc}(P)$, we have $n_b(s)=8N$, where $N$ is the dimension of the folded StrongSperner instance $\mathcal I(S,P)$, and for every $b$ of length $8N$ the first $N$ bits of $\Lambda(s,b)$ are the labels of $\mathcal I(S,P)$ at the point whose $i$-th coordinate is the number of ones in block $i$ of $b$.
--
--   This is what makes the labelling of $\mathcal I(S,P)$ available as a polynomial-size circuit.
-- source:
--   Glue of the reduction End-of-Line ≤ threshold games (DFHM arXiv:2209.15149 §3.2, Theorem 4.23), cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue

namespace ContiguousCake597.Approximate.HD

theorem lam_impl : ∃ (nb : List Bool → ℕ) (Λ : List (Option (Bool ⊕ Bool)) → List Bool),
    CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true) ∧
    CookPvsNP.PolyTimeComputable Λ ∧ (∀ s, 1 ≤ nb s) ∧
    (∀ s x, x.length = nb s → (Λ (pairEnc s x)).length = nb s) ∧
    ∀ S P : ConstrSOSP.Circuit, S.WF → P.WF → S.n = P.n → 1 ≤ S.n →
      nb (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) = (IF S P).N * 8 ∧
      ∀ bs : List Bool, bs.length = (IF S P).N * 8 → ∀ i : Fin (IF S P).N,
        (Λ (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) bs)).getD i.val false =
          (IF S P).lab (unaryDec (IF S P).N 8 bs) i := by sorry

end ContiguousCake597.Approximate.HD
