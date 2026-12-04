-- Prove2me | Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:49:30.432772+00:00
-- url     : https://prove2.me/theorems/5188689a-ef30-5568-87c1-19e9e63bd545
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char conj 47ce678835b2: P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char conj 47ce678835b2
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char conj 47ce678835b2 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv add Equiv Add Haar Char conj 47ce678835b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L29-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L29-L57

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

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
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G]

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2 {G' : Type*} [AddGroup G'] [TopologicalSpace G']
    [MeasurableSpace G'] [BorelSpace G'] [IsTopologicalAddGroup G'] [LocallyCompactSpace G']
    (b : G ≃ₜ+ G') (H : G ≃ₜ+ G) :
    addEquivAddHaarChar ((b.symm.trans H).trans b) = addEquivAddHaarChar H := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«addEquivAddHaarChar_conj» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2
