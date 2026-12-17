-- Prove2me | Theorems.hex_65.hex_a3.Thm_BKMultiUnit_extremal_fixed_supply_test
-- name    : BKMultiUnit.extremal_fixed_supply_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:00:15.214619+00:00
-- url     : https://prove2.me/theorems/65a339b2-79f2-5662-b009-1d207f213654
-- title:
--   A fixed supply can be tested at the extremal monopoly reserves
-- statement:
--   Fix a supply $s\le m\le n$, a number $k$ of extra buyers, a regularity parameter $\lambda\in[0,1]$ and a target $0<\Gamma\le1$. Let $T_a$ range over the paper's admissible truncated distributions with upper endpoint $a$. The uniform revenue guarantee
--   $$
--   \forall F\in\mathcal F_{\lambda\text{-Reg}},\qquad \Gamma\,\mathrm{RevOPT}_{m:n}(F)\le \mathrm{RevVCG}_{s:n+k}(F)
--   $$
--   holds exactly when it holds for each $T_a$ with its reserve set to $a$. The criterion applies before taking the minimum over extra buyers or the choice of supply.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, proof of Proposition 5.1, pp. 48–51, fixed-supply guarantee in Eq. (21), and Proposition 4.1, p. 15.

import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.extremal_fixed_supply_test (l : ℝ) (hl : l ∈ Set.Icc (0:ℝ) 1) (s m n k : ℕ) (hs : s ≤ m) (hm : m ≤ n)
    (Γ : ℝ) (hΓ : Γ ∈ Set.Ioc (0:ℝ) 1) :
    (∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) ↔
    (∀ a : ℝ, 1 ≤ a → (l = 0 → a ≤ Real.exp 1) → (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) →
      let T := if l = 0 then truncExp a else truncGP l a
      ENNReal.ofReal Γ * revOPTWith m n T a ≤ revVCG s (n+k) T) := by sorry
