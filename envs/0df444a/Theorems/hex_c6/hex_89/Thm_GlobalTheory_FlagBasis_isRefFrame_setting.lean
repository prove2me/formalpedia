-- Prove2me | Theorems.hex_c6.hex_89.Thm_GlobalTheory_FlagBasis_isRefFrame_setting
-- name    : GlobalTheory.FlagBasis.isRefFrame_setting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:19.122125+00:00
-- url     : https://prove2.me/theorems/c689cfb9-f6b6-4957-ac3a-3d9e4dbf2017
-- title:
--   Flag Basis: is Ref Frame setting
-- statement:
--   The Flag Basis construction uses the is Ref Frame setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagLevelCharacterEqPsiDivN.lean#L49-L52

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis

theorem GlobalTheory.FlagBasis.isRefFrame_setting {D : Formalism.BasicNotions.D7} (X : HidaSetting D) :
    IsRefFrame X.B.I X.B.g X.e0 X.f0 X.z0 X.bw X.bwd X.ew := by sorry
