-- Prove2me | Theorems.hex_7c.hex_8f.Thm_NetworkEquilibriumCLS_LinearNash_localopt_in_pls
-- name    : NetworkEquilibriumCLS.LinearNash.localopt_in_pls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:24:12.228851+00:00
-- url     : https://prove2.me/theorems/7c8f7812-fcce-4a76-93da-98102a5da3d3
-- title:
--   LocalOpt lies in PLS
-- statement:
--   The canonical PLS problem LocalOpt belongs to the class PLS:
--
--   $$\textsc{LocalOpt}\in\mathrm{PLS}.$$
--
--   An instance of LocalOpt consists of two well-formed Boolean circuits $p,g:[2^n]\to[2^n]$ (potential and neighbour function, with $n$ inputs and $n$ outputs, built from $\wedge,\vee,\neg$ gates); an answer is an $n$-bit string naming a node $v$ with $p(g(v))\ge p(v)$. Membership in PLS means: LocalOpt is total (every instance has an answer — a node minimising $p$), answers have polynomially bounded length (exactly $n$ bits), answers are checkable in polynomial time (by evaluating the two circuits), and LocalOpt reduces to itself.
--
--   This is the hypothesis needed to apply the PLS-hardness of Local-Max-Cut (Schäffer–Yannakakis) to the discrete local-search instance of Lemma 3.1, in the proof of Lemma 3.2.
--
--   **Formalization Note** PLS is the class `InPLS` of TFNP problems (total, length-bounded, Cook-polynomial-time checkable) that reduce to `ConstrSOSP.LocalOpt`; the checker runs on Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Lemma 3.2 (p.9): 'We apply the standard PLS reduction of Schäffer and Yannakakis [1991]'; LocalOpt as in arXiv:2604.02285, Definition 4.1, p.17

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

theorem localopt_in_pls : InPLS ConstrSOSP.LocalOpt := by sorry

end NetworkEquilibriumCLS.LinearNash
