-- Prove2me | Theorems.hex_b0.hex_e7.Thm_HodgeComputer_EightPlaneConfiguration_F_ne_zero
-- name    : HodgeComputer.EightPlaneConfiguration.F_ne_zero
-- status  : Proved
-- author  : @karlmpac
-- created : 2026-12-11T11:37:21.2208+00:00
-- url     : https://prove2.me/theorems/b0e789b0-01cd-514f-ac51-e237ec7e42c0
-- title:
--   The EightPlaneConfiguration sextic is nonzero
-- statement:
--   The sextic $F$ of the “Eight planes · contact arrangement” instance (the $236$-term hypersurface of https://hodge.computer/#case/eight-plane-configuration with source term $A = X_0^3 Y_0^3$ and pole parameter $q = 1$) is not the zero polynomial. $F$ is homogeneous of degree six and its value at $(1,0,0,0,0,0)$ is $31218 \cdot \tfrac{1}{31213} \neq 0$: every monomial of $F$ except $X_0^6$ contains a positive power of one of the five remaining variables, so evaluation at that point leaves exactly the coefficient of $X_0^6$.
-- source:
--   Child node of the reduction of HodgeComputer.EightPlaneConfiguration.normalChart_residue_solvable (Prove2Me mission: Eight planes · contact arrangement); template: HodgeComputer.DiagonalPermutation.F_ne_zero. Instance data: https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/eight-plane-configuration/instance.rec

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration

set_option autoImplicit false
open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem HodgeComputer.EightPlaneConfiguration.F_ne_zero : F ≠ 0 := by sorry
