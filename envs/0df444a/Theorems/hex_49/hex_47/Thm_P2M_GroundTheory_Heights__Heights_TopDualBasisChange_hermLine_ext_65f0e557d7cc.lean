-- Prove2me | Theorems.hex_49.hex_47.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_hermLine_ext_65f0e557d7cc
-- name    : P2M_GroundTheory_Heights__Heights_TopDualBasisChange_hermLine_ext_65f0e557d7cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:42:20.143509+00:00
-- url     : https://prove2.me/theorems/4947a4d0-ce66-53e6-84c6-c2e047cad124
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Basis Change herm Line ext 65f0e557d7cc: P2 M Ground Theory Heights  Heights Top Dual Basis Change herm Line ext 65f0e557d7cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Basis Change herm Line ext 65f0e557d7cc construction uses the P2 M Ground Theory Heights  Heights Top Dual Basis Change herm Line ext 65f0e557d7cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopBasisChange.lean#L14-L20

import Mathlib
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Theorems.hex_40.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_TopDualMetricChange_hermLine_ext_becd6d44a974

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualBasisChange

theorem P2M_GroundTheory_Heights__Heights_TopDualBasisChange_hermLine_ext_65f0e557d7cc {ι : Unit → Type} [∀ k, Fintype (ι k)] {A B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    (ha : A.a = B.a) (hh : A.h = B.h) : A = B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualBasisChange».«hermLine_ext» := P2M_GroundTheory_Heights__Heights_TopDualBasisChange_hermLine_ext_65f0e557d7cc
