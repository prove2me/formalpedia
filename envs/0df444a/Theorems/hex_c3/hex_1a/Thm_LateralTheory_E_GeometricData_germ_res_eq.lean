-- Prove2me | Theorems.hex_c3.hex_1a.Thm_LateralTheory_E_GeometricData_germ_res_eq
-- name    : LateralTheory.E.GeometricData.germ_res_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:10.396152+00:00
-- url     : https://prove2.me/theorems/c31ab175-7ba7-5723-8ce8-16977f654588
-- title:
--   Geometric Data: germ res eq
-- statement:
--   The Geometric Data construction uses the germ res eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L23-L26

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_0c.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_GeometricDataOfLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.GeometricData

theorem LateralTheory.E.GeometricData.germ_res_eq {Z : Scheme.{0}} [IsIntegral Z] (U W : Z.Opens) (h : W ≤ U) [Nonempty U] [Nonempty W]
    (s : Γ(Z, U)) : Z.germToFunctionField W (Z.presheaf.map (homOfLE h).op s) = Z.germToFunctionField U s := by sorry
