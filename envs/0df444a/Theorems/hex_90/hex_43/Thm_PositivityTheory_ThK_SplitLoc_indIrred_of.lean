-- Prove2me | Theorems.hex_90.hex_43.Thm_PositivityTheory_ThK_SplitLoc_indIrred_of
-- name    : PositivityTheory.ThK.SplitLoc.indIrred_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:17:18.66767+00:00
-- url     : https://prove2.me/theorems/9043d77f-e420-57ed-aa40-bf938dff184c
-- title:
--   Split Loc: ind Irred of
-- statement:
--   The Split Loc construction uses the ind Irred of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L123-L145

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}

theorem PositivityTheory.ThK.SplitLoc.indIrred_of (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : IndIrred := by sorry
