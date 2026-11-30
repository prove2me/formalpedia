-- Prove2me | Theorems.hex_da.hex_42.Thm_RecGaussColoring_Main_DN_common_phase_sound
-- name    : RecGaussColoring.Main.DN.common_phase_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:48.582062+00:00
-- url     : https://prove2.me/theorems/da42fbd0-fc6a-5b5f-9567-40ac389f0bcf
-- title:
--   Soundness of Blum's common-neighbour phase
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   If the common-neighbour phase returns a list $\mathrm{out}$, then $\mathrm{out}$ is progress towards a $kk$-colouring with constant $1$:
--   $$\mathrm{commonPhase}_P(G)=\mathrm{some}(\mathrm{out})\ \Longrightarrow\ \mathrm{IsProgress}(1,kk,G,\mathrm{out}).$$
--
--   Either the multichromatic test produced type-1/type-2 progress, or the common neighbourhood $N(u)\cap N(v)$ is multichromatic in every proper 3-colouring, which forces $u$ and $v$ to receive the third colour (same-colour progress).
-- source:
--   A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Theorem 3 and Corollary 4; Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Lemma 5

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem common_phase_sound (P : Prm) (I : Graph3) (out : List ℤ)
    (h : commonPhase I P = some out) : IsProgress 1 (P.kk I.n : ℝ) I out := by sorry

end RecGaussColoring.Main.DN
