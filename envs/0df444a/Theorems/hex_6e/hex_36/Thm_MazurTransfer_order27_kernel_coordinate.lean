-- Prove2me | Theorems.hex_6e.hex_36.Thm_MazurTransfer_order27_kernel_coordinate
-- name    : MazurTransfer.order27_kernel_coordinate
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T13:38:19.127782+00:00
-- url     : https://prove2.me/theorems/6e36fd5c-5622-4fa8-ab31-65189fe3aa59
-- title:
--   The order-27 trisection yields a kernel-cubic coordinate
-- statement:
--   Let $T,N,D$ be the fixed trisection, numerator and denominator polynomials formed by summing the imported chunks, and let $M(f,Z)$ be the fixed kernel cubic. For $f,\xi\in\mathbb Q$, $$T(f,\xi)=0\ \land\ D(f,\xi)\ne0\quad\Longrightarrow\quad M\bigl(f,N(f,\xi)/D(f,\xi)\bigr)=0.$$ This identity is the first rational-map step in the downstream third-hauptmodul-leg construction. It asserts a relation for the displayed explicit coordinate, under precisely the original hypotheses.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c: MazurTorsion.Kubert.OrderTwentySevenLegStagesB.KernelCubic, kernel_cubic_at. Full signature extracted from Lean AST ranges. Original aggregation and regularity proofs retained; expensive primitive identities use exact public certificates.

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

theorem MazurTransfer.order27_kernel_coordinate {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0)
    (hD : tlD0 f ξ + tlD1 f ξ ≠ 0) :
    kernelCubicM f (((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) / (tlD0 f ξ + tlD1 f ξ)) = 0
       := by sorry
