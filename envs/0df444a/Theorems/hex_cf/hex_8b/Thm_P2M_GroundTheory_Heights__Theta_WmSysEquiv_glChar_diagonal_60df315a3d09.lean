-- Prove2me | Theorems.hex_cf.hex_8b.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_diagonal_60df315a3d09
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_diagonal_60df315a3d09
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:43.845642+00:00
-- url     : https://prove2.me/theorems/cf8baaec-97fc-578d-a989-a181a3dd7bbe
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char diagonal 60df315a3d09: P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char diagonal 60df315a3d09
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char diagonal 60df315a3d09 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char diagonal 60df315a3d09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L112-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L112-L153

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

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_diagonal_60df315a3d09 {D : ι → F} (h : (Matrix.diagonal D).det ≠ 0) :
    glChar (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h) =
      distribHaarChar F (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«glChar_diagonal» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_diagonal_60df315a3d09
