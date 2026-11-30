-- Prove2me | Theorems.hex_54.hex_7f.Thm_OpenProblems_QEDE005_lamP_two_lt
-- name    : OpenProblems.QEDE005.lamP_two_lt
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-30T18:23:55.350652+00:00
-- url     : https://prove2.me/theorems/547f5478-0206-5dc8-be6b-bdb0f78556ca
-- title:
--   QED-E005: strict Faber--Krahn at the disk endpoint
-- statement:
--   Let $U_p=\{|x|^p+|y|^p<1\}$ and $\Lambda(p)=\lambda_1(U_p)\,|U_p|$. The theorem asserts that $\Lambda(2)<\Lambda(q)$ for every $q>2$. Since $U_2$ is the unit disk, $\Lambda(2)=\pi j_{0,1}^2$ is the Faber--Krahn minimum among all planar domains of unit area. For $q>2$ the superellipse $U_q$ is not a disk, so the equality case of Faber--Krahn is excluded and the inequality is strict. This is the endpoint case $p=2$ of the strict monotonicity theorem.
-- source:
--   QED-E005, https://floration.github.io/QED/#QED-E005; Faber--Krahn inequality, equality case for the disk.

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005

open MeasureTheory

namespace OpenProblems.QEDE005
noncomputable section

theorem lamP_two_lt {q : ℝ} (hq : 2 < q) : LamP 2 < LamP q := by sorry

end
end OpenProblems.QEDE005
