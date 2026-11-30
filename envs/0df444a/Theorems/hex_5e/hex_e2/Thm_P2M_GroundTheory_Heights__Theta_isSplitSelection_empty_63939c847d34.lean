-- Prove2me | Theorems.hex_5e.hex_e2.Thm_P2M_GroundTheory_Heights__Theta_isSplitSelection_empty_63939c847d34
-- name    : P2M_GroundTheory_Heights__Theta_isSplitSelection_empty_63939c847d34
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:48.899734+00:00
-- url     : https://prove2.me/theorems/5ee28108-2c54-5b18-97c4-a2e5278700c1
-- title:
--   P2 M Ground Theory Heights  Theta is Split Selection empty 63939c847d34: P2 M Ground Theory Heights  Theta is Split Selection empty 63939c847d34
-- statement:
--   The P2 M Ground Theory Heights  Theta is Split Selection empty 63939c847d34 construction uses the P2 M Ground Theory Heights  Theta is Split Selection empty 63939c847d34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/UnitLevels/KrCharsStatements.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/UnitLevels/KrCharsStatements.lean#L179-L181

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f7.hex_25.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrFieldExample
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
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
open NumberField NumberField.InfinitePlace IsDedekindDomain ComplexConjugate
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing nonZeroDivisors
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem P2M_GroundTheory_Heights__Theta_isSplitSelection_empty_63939c847d34 (c : E ≃ₐ[F] E) : IsSplitSelection c ∅ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isSplitSelection_empty» := P2M_GroundTheory_Heights__Theta_isSplitSelection_empty_63939c847d34
