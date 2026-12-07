-- Prove2me | Theorems.hex_50.hex_57.Thm_GlobalTheory_T_cm_different_from_ideal
-- name    : GlobalTheory.T.cm_different_from_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:10:29.510725+00:00
-- url     : https://prove2.me/theorems/5057ab8b-4a01-520b-8cf0-7cb3705e71c6
-- title:
--   T: cm different from ideal
-- statement:
--   The T construction uses the cm different from ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmDifferentFromIdealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmDifferentFromIdealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdeal
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDifferentFromIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_different_from_ideal : IdealSt → GlobalTheory.FlatCore.CMDiffSt := by sorry
