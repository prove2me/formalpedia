-- Prove2me | Theorems.hex_58.hex_13.Thm_ContiguousCake597_Approximate_HD_eolGraph_end
-- name    : ContiguousCake597.Approximate.HD.eolGraph_end
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:07:45.872934+00:00
-- url     : https://prove2.me/theorems/58134fc0-a5cc-43a7-882d-f07165fef46e
-- title:
--   Endpoints of the End-of-Line line graph are solutions
-- statement:
--   Let $S,P$ be well-formed Boolean circuits on $n$ bits with $S(0^n)\ne0^n$. Let $w$ be an endpoint of their line graph, meaning $w$ has exactly one of an in-edge and an out-edge, or $w=0$ has no out-edge. Then the $n$-bit string of $w$ is an End-of-Line solution:
--   $$P(S(w))\ne w\qquad\text{or}\qquad\big(S(P(w))\ne w\ \text{ and }\ w\ne0^n\big).$$
--   This is the last step of every hardness proof that decodes a solution through the line graph.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.1 (StrongSperner, Theorem 3.1 cited from DSZ21; Remark 3: End-of-Line → Sperner via Chen–Deng embedding); cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_8a.hex_40.Def_ContiguousCake597_Approximate_HDLine

namespace ContiguousCake597.Approximate.HD

theorem eolGraph_end (S P : ConstrSOSP.Circuit) (hS : S.WF) (hP : P.WF) (hn : S.n = P.n)
    (hS0 : S.eval (List.replicate S.n false) ≠ List.replicate S.n false) (w : ℕ)
    (h : (eolGraph S P).End w) : QuasiStrictNE.EOLSolution S P (bitsN S.n w) := by sorry

end ContiguousCake597.Approximate.HD
