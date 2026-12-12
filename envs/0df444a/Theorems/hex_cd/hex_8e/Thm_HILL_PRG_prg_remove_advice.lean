-- Prove2me | Theorems.hex_cd.hex_8e.Thm_HILL_PRG_prg_remove_advice
-- name    : HILL.PRG.prg_remove_advice
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:08.648898+00:00
-- url     : https://prove2.me/theorems/cd8eea2b-271b-5093-a804-e020ba596a9b
-- title:
--   Proposition 4.17 — removing mild nonuniformity from a PRG
-- statement:
--   Let $g$ be a mildly nonuniform pseudorandom generator: a P-time function ensemble $g(a,x)$ with $x\in\{0,1\}^{t_n}$, $g(a,x)\in\{0,1\}^{\ell_n}$, $\ell_n>t_n$, and a polynomially bounded integer advice sequence $a_n$ (not necessarily computable) such that $g(a_n,X)$ is computationally indistinguishable from uniform for $X\in_U\{0,1\}^{t_n}$. Then a uniform pseudorandom generator exists:
--
--   $$
--   \exists\,g'\ \text{P-time, no advice, with}\ \ell'_n>t'_n\ \text{and}\ g'(X')\approx_c U_{\ell'_n}.
--   $$
--
--   This is Proposition 4.17 together with the remark after it: first stretch each $g(i,\cdot)$ with Proposition 3.6 to more than $(k_n+1)t_n$ bits, then output the exclusive-or of the stretched outputs over all candidate advice values $i\in\{0,\dots,k_n\}$ on independent seeds. It is the last step of the paper's construction.
--
--   **Formalization Note** The hypothesis is the model's `IsPRG G a`, which includes polynomial boundedness of $a$; the conclusion is `IsPRG G' (fun _ => 0)`.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, pp. 1381–1382, Proposition 4.17 and the following remark (with Proposition 3.6, p. 1373); https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- Proposition 4.17: a PRG that uses polynomially bounded integer advice yields a
uniform PRG. -/
theorem prg_remove_advice (G : FunEns) (a : ℕ → ℕ) (hG : IsPRG G a) :
    ∃ G' : FunEns, IsPRG G' (fun _ => 0) := by sorry

end HILL.PRG
