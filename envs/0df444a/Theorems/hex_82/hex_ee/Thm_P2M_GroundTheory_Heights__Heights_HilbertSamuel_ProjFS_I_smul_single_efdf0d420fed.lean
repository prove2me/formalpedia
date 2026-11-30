-- Prove2me | Theorems.hex_82.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_I_smul_single_efdf0d420fed
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_I_smul_single_efdf0d420fed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:26.694437+00:00
-- url     : https://prove2.me/theorems/82eeebe2-2324-5364-b45b-c5526528ad70
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS I smul single efdf0d420fed: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS I smul single efdf0d420fed
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS I smul single efdf0d420fed construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj FS I smul single efdf0d420fed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L240-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanProjective.lean#L240-L243

import Mathlib
import Definitions.hex_17.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanObjects
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
  GroundTheory.Heights₂.Heights.CP
open scoped ComplexConjugate ENNReal ContDiff Matrix
noncomputable section
variable {N : ℕ}
open ProjFS
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFS

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_I_smul_single_efdf0d420fed (i : Fin N) : Complex.I • (Pi.single i 1 : Fin N → ℂ) = Pi.single i Complex.I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFS».«I_smul_single» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_I_smul_single_efdf0d420fed
