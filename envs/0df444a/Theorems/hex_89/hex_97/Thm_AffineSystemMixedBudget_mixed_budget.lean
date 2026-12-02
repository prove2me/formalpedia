-- Prove2me | Theorems.hex_89.hex_97.Thm_AffineSystemMixedBudget_mixed_budget
-- name    : AffineSystemMixedBudget.mixed_budget
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:42:51.717331+00:00
-- url     : https://prove2.me/theorems/8997c791-23e5-5431-a446-8312cea3ead8
-- title:
--   Small mixed-budget IPS certificates for affine systems with CNF on a variable set
-- statement:
--   Over F₂, let P₁,…,Pₚ be arbitrary polynomial constraints, and let A₁,…,Aₖ be explicitly given affine forms with a supplied constant matrix t satisfying Aᵣ = Σⱼ tᵣⱼPⱼ as formal polynomial identities. Let a CNF consist of finite sets of literals, all supported on a designated set U of variables. If the system Aᵣ=0 together with this CNF is unsatisfiable on Boolean assignments, then there is a division-free, topologically ordered shared arithmetic DAG over the original variables, one placeholder for each Pⱼ, one for each CNF clause, and one for each Boolean axiom xᵢ²+xᵢ. The DAG has binary addition and multiplication gates, counted 0 and 1 constant gates, and may share any earlier node. Its output C has C(x,0,0,0)=0 and C(x,P,clause-violation,x²+x)=1 as formal polynomial identities, is linear in all placeholders (coefficients may depend polynomially on x), and has joint total degree at most |U|+1, assigning weight one to every variable and placeholder. The DAG node count includes all input nodes and arithmetic gates. There is an absolute constant K such that this count is at most K·2^|U|·(m+|U|+1), where m is the explicit inputEncodingSize: it includes variable, constraint, affine-row, clause and U counts; literal occurrences with index-encoding allowance; the support, exponent and variable-index encoding allowances for each Pⱼ; the affine-form support and constant data; and the nonzero entries and index-encoding allowance of the supplied expansion matrix t. The assertion is existence of a certificate DAG, not an algorithmic construction-time claim. Empty U is included.
-- source:
--   Research candidate event P06:360, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_73.hex_a0.Def_AffineSystemMixedBudget

theorem AffineSystemMixedBudget.mixed_budget : AffineSystemMixedBudget.MixedBudgetStatement := by sorry
