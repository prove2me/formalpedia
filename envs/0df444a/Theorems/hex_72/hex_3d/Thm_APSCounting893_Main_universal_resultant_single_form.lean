-- Prove2me | Theorems.hex_72.hex_3d.Thm_APSCounting893_Main_universal_resultant_single_form
-- name    : APSCounting893.Main.universal_resultant_single_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:53:27.614505+00:00
-- url     : https://prove2.me/theorems/723d39a4-52d5-450d-a2da-06b5d3846283
-- title:
--   One-variable base case for the actual normalized resultant
-- statement:
--   Let $K$ be an algebraically closed field of characteristic zero and let $\phi$ be a homogeneous form of positive degree $b$ in one variable. The actual normalized universal resultant satisfies
--   $$\operatorname{Res}_{b}(\phi)=\phi(1).$$
--   Equivalently, the resultant of the single form $aX^b$ is its coefficient $a$.
--
--   This is the one-variable base case of the source's homotopy-resultant recursion, including when the coefficient is zero.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.6, its base-case proof, printed p. 35 (PDF p. 37), https://arxiv.org/pdf/2602.17904, citing Jouanolou (1991), Example 2.1. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.universal_resultant_single_form
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (b : ℕ) (hb : 0 < b)
    (phi : MvPolynomial (Fin 1) K) (hPhi : phi.IsHomogeneous b) :
    homogeneousResultant (fun _ : Fin 1=>b) (fun _=>phi)=
      MvPolynomial.eval (fun _ : Fin 1=>1) phi := by sorry
