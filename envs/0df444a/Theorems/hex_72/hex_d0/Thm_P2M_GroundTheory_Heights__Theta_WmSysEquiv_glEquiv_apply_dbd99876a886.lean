-- Prove2me | Theorems.hex_72.hex_d0.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_glEquiv_apply_dbd99876a886
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_glEquiv_apply_dbd99876a886
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:12.564844+00:00
-- url     : https://prove2.me/theorems/72d0df19-fc07-5708-bf9b-d30aac68e4ea
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Equiv apply dbd99876a886: P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Equiv apply dbd99876a886
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Equiv apply dbd99876a886 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Equiv apply dbd99876a886 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L79-L81

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Theorems.hex_b0.hex_0e.Thm_GroundTheory_Automorphic_Measures_glEquiv_apply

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

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_glEquiv_apply_dbd99876a886 (g : GL ι F) (x : ι → F) :
    glEquiv F ι g x = (g : Matrix ι ι F).mulVec x := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«glEquiv_apply» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_glEquiv_apply_dbd99876a886
