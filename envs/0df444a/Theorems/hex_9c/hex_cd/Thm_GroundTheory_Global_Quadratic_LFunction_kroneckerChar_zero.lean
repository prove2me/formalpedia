-- Prove2me | Theorems.hex_9c.hex_cd.Thm_GroundTheory_Global_Quadratic_LFunction_kroneckerChar_zero
-- name    : GroundTheory.Global.Quadratic.LFunction_kroneckerChar_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:06.635071+00:00
-- url     : https://prove2.me/theorems/9ccdb9aa-4508-593b-88cc-14de8e8969fd
-- title:
--   Quadratic: LFunction kronecker Char zero
-- statement:
--   The Quadratic construction uses the LFunction kronecker Char zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L178-L186

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.LFunction_kroneckerChar_zero (hd : discr K < 0) :
    DirichletCharacter.LFunction (kroneckerChar K) 0 = 2 * classNumber K / torsionOrder K := by sorry
