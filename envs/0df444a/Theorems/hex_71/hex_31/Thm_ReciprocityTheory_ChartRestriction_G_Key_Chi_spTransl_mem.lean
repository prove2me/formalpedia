-- Prove2me | Theorems.hex_71.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_spTransl_mem
-- name    : ReciprocityTheory.ChartRestriction.G.Key.Chi.spTransl_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:14:23.195168+00:00
-- url     : https://prove2.me/theorems/7131cc09-dc6f-4b2a-8714-999fbf10060f
-- title:
--   Chi: sp Transl mem
-- statement:
--   The Chi construction uses the sp Transl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SymplecticGenerators/SymplecticCharacters/GenBase.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SymplecticGenerators/SymplecticCharacters/GenBase.lean#L12-L12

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

theorem ReciprocityTheory.ChartRestriction.G.Key.Chi.spTransl_mem {S : Matrix (Fin g) (Fin g) ℤ} (hS : S.IsSymm) : spTransl S ∈ spH g := by sorry
