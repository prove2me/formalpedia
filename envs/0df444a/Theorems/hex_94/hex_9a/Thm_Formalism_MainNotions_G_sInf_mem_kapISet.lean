-- Prove2me | Theorems.hex_94.hex_9a.Thm_Formalism_MainNotions_G_sInf_mem_kapISet
-- name    : Formalism.MainNotions.G.sInf_mem_kapISet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:27:19.656628+00:00
-- url     : https://prove2.me/theorems/949a9533-fa7b-52ee-b97f-cbe74ff945d5
-- title:
--   G: s Inf mem kap ISet
-- statement:
--   The G construction uses the s Inf mem kap ISet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DefsInst.lean#L68-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DefsInst.lean#L68-L114

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G

theorem Formalism.MainNotions.G.sInf_mem_kapISet {D : D7} (L : SizeData₂ D) (K : Consts) (p n' : ℕ) (TT : Finset (Fin n')) (a b : Fin n' → ℤ) :
    sInf (kapISet L K p n' TT a b) ∈ kapISet L K p n' TT a b := by sorry
