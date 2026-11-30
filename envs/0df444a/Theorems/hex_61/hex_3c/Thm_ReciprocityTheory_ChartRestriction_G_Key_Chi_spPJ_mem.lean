-- Prove2me | Theorems.hex_61.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_spPJ_mem
-- name    : ReciprocityTheory.ChartRestriction.G.Key.Chi.spPJ_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:14:33.187307+00:00
-- url     : https://prove2.me/theorems/613c2f0f-6569-4241-bd98-512d3fcf2063
-- title:
--   Chi: sp PJ mem
-- statement:
--   The Chi construction uses the sp PJ mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SymplecticGenerators/SymplecticCharacters/GenBase.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SymplecticGenerators/SymplecticCharacters/GenBase.lean#L135-L142

import Definitions.hex_83.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_SpGenStatement
import Definitions.hex_7a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.Key.Chi.spPJ_mem (j : Fin g) : spPJ j ∈ spH g := by sorry
