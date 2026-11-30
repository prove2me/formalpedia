-- Prove2me | Theorems.hex_62.hex_2d.Thm_LateralTheory_E_GeometricData_embedAffine
-- name    : LateralTheory.E.GeometricData.embedAffine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:21.55614+00:00
-- url     : https://prove2.me/theorems/622dc5a0-e87b-527d-b8c3-ca358b3de2a0
-- title:
--   Geometric Data: embed Affine
-- statement:
--   The Geometric Data construction uses the embed Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L28-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L28-L74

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

theorem LateralTheory.E.GeometricData.embedAffine : EmbedAffine := by sorry
