-- Prove2me | Theorems.hex_6e.hex_51.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_apply_768b7a200af9
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_apply_768b7a200af9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:30.448483+00:00
-- url     : https://prove2.me/theorems/6e516421-f3bc-5dd4-9aba-07f65e46451e
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char apply 768b7a200af9: P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char apply 768b7a200af9
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char apply 768b7a200af9 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char apply 768b7a200af9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L110-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L110-L110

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

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_apply_768b7a200af9 (g : GL ι F) : glChar g = piChar (glEquiv F ι g) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«glChar_apply» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_apply_768b7a200af9
