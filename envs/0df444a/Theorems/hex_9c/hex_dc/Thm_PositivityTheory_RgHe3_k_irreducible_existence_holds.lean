-- Prove2me | Theorems.hex_9c.hex_dc.Thm_PositivityTheory_RgHe3_k_irreducible_existence_holds
-- name    : PositivityTheory.RgHe3.k_irreducible_existence_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:47.032905+00:00
-- url     : https://prove2.me/theorems/9cdc4d68-a724-5836-94e6-376ec15aee9e
-- title:
--   Rg He3: k irreducible existence holds
-- statement:
--   The Rg He3 construction uses the k irreducible existence holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean#L63-L69

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgHe3.k_irreducible_existence_holds : KIrrEx := by sorry
