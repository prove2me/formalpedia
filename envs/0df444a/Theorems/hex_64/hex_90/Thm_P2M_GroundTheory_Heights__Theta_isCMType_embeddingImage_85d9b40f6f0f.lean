-- Prove2me | Theorems.hex_64.hex_90.Thm_P2M_GroundTheory_Heights__Theta_isCMType_embeddingImage_85d9b40f6f0f
-- name    : P2M_GroundTheory_Heights__Theta_isCMType_embeddingImage_85d9b40f6f0f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:57.285083+00:00
-- url     : https://prove2.me/theorems/6490f188-49f5-5b9e-a951-d84f84b10167
-- title:
--   P2 M Ground Theory Heights  Theta is CMType embedding Image 85d9b40f6f0f: P2 M Ground Theory Heights  Theta is CMType embedding Image 85d9b40f6f0f
-- statement:
--   The P2 M Ground Theory Heights  Theta is CMType embedding Image 85d9b40f6f0f construction uses the P2 M Ground Theory Heights  Theta is CMType embedding Image 85d9b40f6f0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/UnitLevels/KrCharsStatements.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/UnitLevels/KrCharsStatements.lean#L198-L206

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

theorem P2M_GroundTheory_Heights__Theta_isCMType_embeddingImage_85d9b40f6f0f [IsTotallyComplex E] : IsCMType (embeddingImage E) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isCMType_embeddingImage» := P2M_GroundTheory_Heights__Theta_isCMType_embeddingImage_85d9b40f6f0f
