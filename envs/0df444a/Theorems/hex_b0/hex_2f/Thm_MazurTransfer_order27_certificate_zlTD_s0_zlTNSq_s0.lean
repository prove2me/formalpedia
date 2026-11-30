-- Prove2me | Theorems.hex_b0.hex_2f.Thm_MazurTransfer_order27_certificate_zlTD_s0_zlTNSq_s0
-- name    : MazurTransfer.order27_certificate_zlTD_s0_zlTNSq_s0
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T13:26:05.581031+00:00
-- url     : https://prove2.me/theorems/b02fea99-c96c-4967-b55a-67e04bce5fdb
-- title:
--   Order-27 polynomial reduction certificate: zlTD_s0_zlTNSq_s0
-- statement:
--   This theorem packages the complete polynomial equalities specified below for rational values of the family parameter and the indicated coordinate. Each equality retains its stated vanishing-polynomial hypothesis, if any; every coefficient is fixed by the imported literal data. These are equality certificates modulo the trisection or kernel-cubic equation, not existence assertions. The named downstream consumer is the construction of the third rational hauptmodul leg in the unconditional order-27 exclusion. Formalization note: the package is precisely the conjunction of the fully quantified original zlTD_s0, zlTNSq_s0 identities in OrderTwentySevenLegStagesC.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c: MazurTorsion/Kubert/OrderTwentySevenLegStagesC.lean, zlTD_s0, zlTNSq_s0. Complete original proof commands and Apache-2.0 header retained. Quantified statements assembled from Lean signature AST ranges.

import Mathlib
import Definitions.hex_f0.hex_09.Def_MazurTransfer_OrderTwentySevenLegs
import Definitions.hex_06.hex_0d.Def_MazurTransfer_OrderTwentySevenTrisectionData
import Definitions.hex_0b.hex_03.Def_MazurTransfer_OrderTwentySevenPolynomialData0
import Definitions.hex_bb.hex_bf.Def_MazurTransfer_OrderTwentySevenPolynomialData1
import Definitions.hex_3d.hex_44.Def_MazurTransfer_OrderTwentySevenPolynomialData2
import Definitions.hex_54.hex_32.Def_MazurTransfer_OrderTwentySevenPolynomialData3
import Definitions.hex_b3.hex_34.Def_MazurTransfer_OrderTwentySevenPolynomialData4
import Definitions.hex_58.hex_c3.Def_MazurTransfer_OrderTwentySevenPolynomialData5

open MazurTorsion.Kubert

theorem MazurTransfer.order27_certificate_zlTD_s0_zlTNSq_s0 :
  (∀ {f Z : ℚ} (hM : kernelCubicM f Z = 0),
(zlE0 f Z) * zlE0 f Z =
      (zlTDP0c0 f Z + zlTDP0c1 f Z) + zlTDP0c2 f Z)
  ∧ (∀ {f Z : ℚ} (hM : kernelCubicM f Z = 0),
(zlTN0 f Z) * ((zlTN0 f Z + zlTN1 f Z) + (zlTN2 f Z + zlTN3 Z)) =
      (zlTNSqP0c0 f Z + zlTNSqP0c1 f Z) + (zlTNSqP0c2 f Z + zlTNSqP0c3 f Z)) := by sorry
