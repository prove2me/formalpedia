-- Prove2me | Theorems.hex_b9.hex_77.Thm_TCS500_Atlas_TCS7518
-- name    : TCS500.Atlas.TCS7518
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:28.831483+00:00
-- url     : https://prove2.me/theorems/b9771462-6b4c-5c92-9dce-699dd944441a
-- title:
--   Nivat's conjecture on rectangular pattern complexity (TCS-7518)
-- statement:
--   Let $A$ be a finite nonempty alphabet and $c:\mathbb Z^2\to A$ a configuration. If for some positive integers m,n the number $P_c(m,n)$ of distinct m-by-n rectangular patterns occurring in c is at most mn, must c have a nonzero global period?
--
--   Put $R_{m,n}=\{0,\ldots,m-1\}\times\{0,\ldots,n-1\}$. A pattern occurring at translation t is the function on this rectangle that sends z to c(z+t). The number of distinct such functions as $t\in\mathbb Z^2$ varies is $P_c(m,n)$. A nonzero global period is a vector $h\in\mathbb Z^2\setminus\{(0,0)\}$ such that c(z+h)=c(z) for every z. Only one period is required, not two linearly independent periods.
--
--   Prove in Lean that every configuration satisfying the rectangular pattern bound has a nonzero period. A counterexample must exhibit a configuration and a rectangle meeting the bound, and prove that every nonzero translation changes the configuration somewhere.
-- source:
--   TCS-7518, Nivat's conjecture on rectangular pattern complexity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7518. C. F. Colle; E. Garibaldi A Modular Structure Theorem for Minimal Periodic Decompositions and Periodicity of Configurations with P_eta(4,n) <= 4n, Statement, introduction and abstract. https://arxiv.org/abs/2606.10193. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.nivat).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7518 :
    TCS500.Full.D.nivat := by sorry
