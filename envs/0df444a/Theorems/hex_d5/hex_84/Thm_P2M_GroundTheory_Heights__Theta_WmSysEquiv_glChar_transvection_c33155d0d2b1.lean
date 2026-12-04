-- Prove2me | Theorems.hex_d5.hex_84.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_transvection_c33155d0d2b1
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_transvection_c33155d0d2b1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:43.997406+00:00
-- url     : https://prove2.me/theorems/d5845585-e061-5b93-817e-a6938c880ac7
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char transvection c33155d0d2b1: P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char transvection c33155d0d2b1
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char transvection c33155d0d2b1 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char transvection c33155d0d2b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L155-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L155-L219

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [SigmaCompactSpace F]

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_transvection_c33155d0d2b1 (t : Matrix.TransvectionStruct ι F) (h : t.toMatrix.det ≠ 0) :
    glChar (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«glChar_transvection» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_transvection_c33155d0d2b1
