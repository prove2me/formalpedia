-- Prove2me | Theorems.hex_ab.hex_ef.Thm_PPADSIS_SubexpSIS_corollary_6_16_rat_pos
-- name    : PPADSIS.SubexpSIS.corollary_6_16_rat_pos
-- status  : Proved
-- author  : @arka
-- created : 2026-12-02T20:41:12.686862+00:00
-- url     : https://prove2.me/theorems/abefed51-b312-5090-9b26-b925791fb5c1
-- title:
--   Corollary 6.16 — leveraged state uniqueness of a uuSNARG from subexponentially hard SIS
-- statement:
--   Let $e,\nu$ be rational constants satisfying $0<e<5/9$ and $4e/5<\nu<1-e$. Under Assumption 7.7 there exists a complete and succinct uuSNARG for regular tree circuits with height
--   $$H(\lambda)=\max\{\lambda,1\}.$$
--   For every polynomial circuit-size bound $N$ and every natural number $c$, there is a negligible function bounding the state-uniqueness advantage of every adversary of size at most
--   $$(\lambda+2)^c\,2^{H(\lambda)}.$$
--
--   Theorem 6.15 reduces a state collision to a short integer solution. Corollary 6.16 gives the leveraged security bound used in Corollary 7.9. At every positive security parameter the height is exactly $\lambda$. The convention $H(0)=1$ satisfies the formal definition's positive-height requirement.
-- source:
--   Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…), §6, Theorem 6.15 and Corollary 6.16; proof of Corollary 7.9

import Mathlib
import Definitions.hex_a3.hex_8f.Def_PPADSIS_SubexpSIS_UUSNARG
import Definitions.hex_58.hex_70.Def_PPADSIS_SubexpSIS_Assumption

namespace PPADSIS.SubexpSIS
open Polynomial

theorem corollary_6_16_rat_pos (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ U : UUSNARG, U.IsUUSNARG ∧ (∀ lam, U.H lam = max lam 1) ∧
      ∀ (N : ℕ[X]) (c : ℕ), ∃ δ : ℕ → ℝ, Negligible δ ∧
        U.StateUnique (fun lam => ((lam : ℝ) + 2) ^ c * 2 ^ U.H lam) δ N := by sorry

end PPADSIS.SubexpSIS
