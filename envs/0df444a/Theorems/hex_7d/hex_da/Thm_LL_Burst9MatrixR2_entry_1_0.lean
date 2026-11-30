-- Prove2me | Theorems.hex_7d.hex_da.Thm_LL_Burst9MatrixR2_entry_1_0
-- name    : LL_Burst9MatrixR2.entry_1_0
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-21T04:42:59.578879+00:00
-- url     : https://prove2.me/theorems/7ddaaf27-b074-412e-aebe-dea7df6ad432
-- title:
--   Lower bound $a_{2,1}\ge 0.1537386$ for Wu's Section 7 matrix, $s=2.3$
-- statement:
--   The integral $\int_{1}^{2.2}\Xi_2(t;2.3,4.50,3.54,2.88,2.43)\,dt$, which is Wu's matrix entry $a_{2,1}$ and the entry in row 1, column 0 of integralMatrix, is at least $\frac{1537386}{10^7}=0.1537386$. Here $\Xi_2$ is the kernel of display 3.22 with $s=2.3$, $s'=4.50$, $\kappa_1=3.54$, $\kappa_2=2.88$, $\kappa_3=2.43$, and a numerical evaluation gives $0.1537386795$, a margin of about $8.0\times 10^{-8}$.
-- source:
--   J. Wu, Chen's double sieve, Goldbach's conjecture and the twin prime problem, Acta Arith. 114, 2004, 215-273, arXiv 0705.1652, display 7.1 on page 30 with the kernel of display 3.22, page 15

import Mathlib
import Definitions.hex_4c.hex_30.Def_LL_Burst9MatrixR2_Params
import Definitions.hex_b1.hex_3f.Def_LL_Burst9MatrixR2_alpha
import Definitions.hex_7c.hex_40.Def_LL_Burst9MatrixR2_ind
import Definitions.hex_ec.hex_c4.Def_LL_Burst9MatrixR2_sigma
import Definitions.hex_e7.hex_5f.Def_LL_Burst9MatrixR2_sigma0
import Definitions.hex_ed.hex_ca.Def_LL_Burst9MatrixR2_Xi1
import Definitions.hex_33.hex_c8.Def_LL_Burst9MatrixR2_Xi2
import Definitions.hex_99.hex_e3.Def_LL_Burst9MatrixR2_tableParams
import Definitions.hex_6e.hex_b0.Def_LL_Burst9MatrixR2_grid
import Definitions.hex_1e.hex_13.Def_LL_Burst9MatrixR2_tableSp
import Definitions.hex_65.hex_11.Def_LL_Burst9MatrixR2_candidateMatrixQ
import Definitions.hex_d0.hex_42.Def_LL_Burst9MatrixR2_tableKernel
import Definitions.hex_33.hex_64.Def_LL_Burst9MatrixR2_integralMatrix

open Real Set intervalIntegral Filter MeasureTheory
open scoped Topology

namespace LL_Burst9MatrixR2
theorem entry_1_0 : (candidateMatrixQ 1 0 : ℝ) ≤ integralMatrix 1 0 := by sorry
end LL_Burst9MatrixR2
