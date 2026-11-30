-- Prove2me | Theorems.hex_cd.hex_52.Thm_RecGaussColoring_Main_DN_common_phase_none
-- name    : RecGaussColoring.Main.DN.common_phase_none
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:47.369915+00:00
-- url     : https://prove2.me/theorems/cd52d85f-beb3-5e1c-ae12-16160ae0c1b2
-- title:
--   No common-neighbour progress implies fewer than $\Psi$ common neighbours
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   Assume $\Psi\ge1$ and $2n\le kk^2\Psi$. If the common-neighbour phase returns nothing, then the global conditions hold: every two distinct vertices $u\neq v$ satisfy
--   $$|N(u)\cap N(v)|<\Psi .$$
--
--   Under $2n\le kk^2\Psi$ the multichromatic test is conclusive on every set of size at least $\Psi$, so a pair with $\Psi$ common neighbours would have produced an output.
-- source:
--   A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Theorem 3; Kawarabayashi–Thorup, Combinatorial coloring of 3-colorable graphs, FOCS 2012, arXiv:1205.1254, Lemma 2

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem common_phase_none (P : Prm) (I : Graph3) (h1 : 1 ≤ P.psi I.n)
    (h2 : 2 * I.n ≤ P.kk I.n ^ 2 * P.psi I.n) (h : commonPhase I P = none) : GlobalOK P I := by sorry

end RecGaussColoring.Main.DN
