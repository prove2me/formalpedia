-- Prove2me | Theorems.hex_ca.hex_0a.Thm_WatsonPseudodeterminism_MASeparation_LB_boost
-- name    : WatsonPseudodeterminism.MASeparation.LB.boost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:38.906325+00:00
-- url     : https://prove2.me/theorems/ca0aaa18-3f2e-5772-85b3-516068392ff8
-- title:
--   Boosting: the protocol accepts most of $R_z$
-- statement:
--   Let $n=r^2$ with $r\ge10^4$ even, $24\le d\le r/100$, and let the state $(t,z,s,R,k)$ satisfy the invariant of the iterative phase for the total function $F'$ (see `IterInv`). If $P$ is a deterministic protocol of depth $\le d$ which errs (with respect to $F'$) on at most $2\%$ of $R_{zJ}=\bigcup_{j}R_{z^{\{j\}}}$ ($j$ ranging over free right blocks), then
--   $$|\{p\in R_z: P(p)=1\}|\ \ge\ 0.55\,|R_z|.$$
--   Although $R_z$ consists of invalid inputs, the invariant $|F'^{-1}(1)\cap R_{zJ}|\ge0.7|R_{zJ}|$ transfers to $R_z$ through Lemma 3 applied to the $0$-rectangles of $P$ and the balance of $R$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4 iterative phase, inequalities (⋆), (†), (‡) and 'Rearranging then yields |P_0 ∩ R_z| ≤ 0.5|R_z|' (pp. 12-13)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- The boosting step of §4: if a depth-d protocol errs on at most 2% of R_{zJ}, then
by the invariant |F'_1 ∩ R_{zJ}| ≥ 0.7|R_{zJ}| it accepts at least 55% of R_z. -/
theorem boost (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool) (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (P : Protocol (BlockInput (gadgetLength (r * r)) (r * r)) (BlockInput (gadgetLength (r * r)) (r * r))) (hP : P.depth ≤ d)
    (herr : (errCount P F' (multiSlice R (flipJ z s)) : ℝ) ≤
      0.02 * ((multiSlice R (flipJ z s)).card : ℝ)) :
    (0.55 : ℝ) * ((slice R z).card : ℝ) ≤
      (((slice R z).filter (fun p => P.eval p.1 p.2 = true)).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
