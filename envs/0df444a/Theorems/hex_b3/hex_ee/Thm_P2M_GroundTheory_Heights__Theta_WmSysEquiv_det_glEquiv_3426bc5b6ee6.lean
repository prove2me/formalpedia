-- Prove2me | Theorems.hex_b3.hex_ee.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_det_glEquiv_3426bc5b6ee6
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_det_glEquiv_3426bc5b6ee6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:57.092483+00:00
-- url     : https://prove2.me/theorems/b3ee427e-7a5e-58ab-9b1f-11f4bc65a692
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv det gl Equiv 3426bc5b6ee6: P2 M Ground Theory Heights  Theta Wm Sys Equiv det gl Equiv 3426bc5b6ee6
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv det gl Equiv 3426bc5b6ee6 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv det gl Equiv 3426bc5b6ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L83-L89

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Theorems.hex_7b.hex_c0.Thm_GroundTheory_Automorphic_Measures_det_glEquiv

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

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_det_glEquiv_3426bc5b6ee6 (g : GL ι F) :
    LinearEquiv.det (glEquiv F ι g) = Matrix.GeneralLinearGroup.det g := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«det_glEquiv» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_det_glEquiv_3426bc5b6ee6
