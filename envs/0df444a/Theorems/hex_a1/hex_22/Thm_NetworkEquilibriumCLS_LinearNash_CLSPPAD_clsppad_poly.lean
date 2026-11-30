-- Prove2me | Theorems.hex_a1.hex_22.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_clsppad_poly
-- name    : NetworkEquilibriumCLS.LinearNash.CLSPPAD.clsppad_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:48:59.792448+00:00
-- url     : https://prove2.me/theorems/a1220827-ee66-5fa5-8909-380d2472edf0
-- title:
--   CLS $\subseteq$ PPAD: the Sperner labelling and the answer decoder are polynomial-time
-- statement:
--   Let $s$ be a binary string (the code of a 3D-Continuous-Localopt instance) and let $M=2^{2|s|+3}$. The two combinatorial maps used in the reduction CLS $\le$ End-of-Line are computable in polynomial time:
--
--   1. the **Sperner label** $(s,y)\mapsto \mathrm{lab}_s(y)\in\{0,1,2,3\}$ of a grid point $y=(y_0,y_1,y_2)$ of the order simplex $\{0\le y_0\le y_1\le y_2\le M\}$, which evaluates the circuit of $s$ at the cube point $r(y)$, maps the resulting point back into the simplex and returns the least non-increased barycentric coordinate (`labCLS`);
--   2. the **answer decoder** $(s,(v_0,\dots,v_3))\mapsto$ an answer string of `clsSearch` read off the four vertices of a fully labelled Kuhn simplex: a Lipschitz violation of the neighbour map $g$ between $r(v_0)$ and some $r(v_b)$, or the $\varepsilon$-local optimum $r(v_0)$, or a Lipschitz violation of the potential $p$ between $r(v_0)$ and $g(r(v_0))$ (`ansCLS`).
--
--   Both statements are in the multi-tape Turing machine model: the input $s$ is encoded as raw bits, natural numbers in binary, lists self-delimited, and the label is output in unary.
--
--   This is the polynomial-time part of the PPAD membership of CLS: it ensures that the End-of-Line circuits built from the Sperner path-following on Kuhn's triangulation, and the decoding of an End-of-Line solution into a CLS answer, run in polynomial time.
--
--   **Formalization Note** `labCLS` and `ansCLS` are the functions of the platform definition `NetworkEquilibriumCLS_LinearNash_CLSPPAD`; the encodings are those of the multi-tape Turing machine library (`encBits`, `encNat`, `encList`, `encPair`, `encUnary`).
-- source:
--   Daskalakis–Papadimitriou, Continuous Local Search, SODA 2011, https://doi.org/10.1137/1.9781611973082.62, Section 2 (Theorem: CLS ⊆ PPAD, via Brouwer/Sperner on a fine triangulation); Papadimitriou 1994, On the complexity of the parity argument and other inefficient proofs of existence, JCSS 48(3), Section 3 (Sperner/Brouwer in PPAD); Fearnley–Goldberg–Hollender–Savani 2022, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, arXiv:2011.01929, Definition 4 (3D-Continuous-Localopt).

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD

namespace NetworkEquilibriumCLS.LinearNash.CLSPPAD

theorem clsppad_poly :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List ℕ => labCLS p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List (List ℕ) => ansCLS p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)))
      Turing.MultiTapeTM.encBits := by sorry

end NetworkEquilibriumCLS.LinearNash.CLSPPAD
