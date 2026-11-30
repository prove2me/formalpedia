-- Prove2me | Theorems.hex_a1.hex_96.Thm_FoundationsML_MultiClass_ovo_is_ecoc_instance
-- name    : FoundationsML.MultiClass.ovo_is_ecoc_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:10.363757+00:00
-- url     : https://prove2.me/theorems/a196a8f8-e15f-4b2a-a9ef-cf2fb81c2eb8
-- title:
--   OVO is a special instance of ternary ECOC: loss decoding equals the OVO majority vote
-- statement:
--   This makes precise the remark of Section 9.4.3 that one-versus-one (OVO) is a special instance of ECOC with ternary codes.
--
--   Let $k$ be the number of classes. The OVO code matrix $M^{\rm OVO}\in\{-1,0,+1\}^{k\times c}$ has $c=k(k-1)/2$ columns, one for each pair of classes $a<b$. In column $(a,b)$ the entry in row $a$ is $-1$, the entry in row $b$ is $+1$, and all other entries are $0$. Let $g_{ab}=f_{ab}(x)$ be the score of the binary classifier of column $(a,b)$ at a point $x$: a positive score votes for $b$, a negative one for $a$. Decode with the loss $L(u)=\frac{1-\operatorname{sgn}(u)}2$ in (9.19), and write $E(l)=\sum_{(a,b)}L\big(m_{l,(a,b)}\,g_{ab}\big)$. For classes $l\ne l'$ let
--   $$
--   V(l,l')=\begin{cases}\operatorname{sgn}(-g_{l l'}) & l<l',\\ \operatorname{sgn}(g_{l' l}) & l'<l,\end{cases}
--   $$
--   which is $+1$ if the classifier for the pair $\{l,l'\}$ votes for $l$, $-1$ if it votes for $l'$, and $0$ on a tie; set $V(l,l)=0$. Then:
--
--   1. for every class $l$, $\displaystyle E(l)=\frac c2-\frac12\sum_{l'=1}^kV(l,l')$;
--   2. consequently, $l$ minimizes the ECOC objective $E$ if and only if $l$ maximizes its net number of pairwise wins $\sum_{l'}V(l,l')$.
--
--   In other words, ECOC decoding with $M^{\rm OVO}$ is exactly the OVO majority vote. Columns that do not involve $l$ contribute the same constant $L(0)=\frac12$ to every class.
--
--   **Formalization Note** Columns are indexed by the subtype `{p : Fin k × Fin k // p.1 < p.2}`; $\operatorname{sgn}$ is `Real.sign` (with $\operatorname{sgn}0=0$).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.3, eq. (9.19), ternary codes and the OVO matrix (p. 232); OVO technique, Section 9.4.2 (pp. 229-230)

import Mathlib

namespace FoundationsML.MultiClass

theorem ovo_is_ecoc_instance {k : ℕ} (g : {p : Fin k × Fin k // p.1 < p.2} → ℝ) :
    (∀ l : Fin k,
      ∑ p, (1 - Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p)) / 2 =
        (Fintype.card {p : Fin k × Fin k // p.1 < p.2} : ℝ) / 2 - (1 / 2) * ∑ l' : Fin k,
          (if h : l < l' then Real.sign (-g ⟨(l, l'), h⟩)
            else if h' : l' < l then Real.sign (g ⟨(l', l), h'⟩) else 0)) ∧
    (∀ l : Fin k,
      (∀ l' : Fin k,
        ∑ p, (1 - Real.sign ((if l = p.1.1 then (-1 : ℝ) else if l = p.1.2 then 1 else 0) * g p)) / 2 ≤
        ∑ p, (1 - Real.sign ((if l' = p.1.1 then (-1 : ℝ) else if l' = p.1.2 then 1 else 0) * g p)) / 2) ↔
      (∀ l' : Fin k,
        ∑ b : Fin k, (if h : l' < b then Real.sign (-g ⟨(l', b), h⟩)
            else if h' : b < l' then Real.sign (g ⟨(b, l'), h'⟩) else 0) ≤
        ∑ b : Fin k, (if h : l < b then Real.sign (-g ⟨(l, b), h⟩)
            else if h' : b < l then Real.sign (g ⟨(b, l), h'⟩) else 0))) := by sorry

end FoundationsML.MultiClass
