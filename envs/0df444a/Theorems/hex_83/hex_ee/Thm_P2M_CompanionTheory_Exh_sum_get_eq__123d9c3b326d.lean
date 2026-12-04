-- Prove2me | Theorems.hex_83.hex_ee.Thm_P2M_CompanionTheory_Exh_sum_get_eq__123d9c3b326d
-- name    : P2M_CompanionTheory_Exh_sum_get_eq__123d9c3b326d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:41.328912+00:00
-- url     : https://prove2.me/theorems/83eec0df-86a5-55b5-ad4b-e6aed704da9e
-- title:
--   P2 M Companion Theory Exh sum get eq  123d9c3b326d: P2 M Companion Theory Exh sum get eq  123d9c3b326d
-- statement:
--   The P2 M Companion Theory Exh sum get eq  123d9c3b326d construction uses the P2 M Companion Theory Exh sum get eq  123d9c3b326d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EquivTripleProductOfIso.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EquivTripleProductOfIso.lean#L28-L34

import Mathlib
import Definitions.hex_1c.hex_57.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidDefs
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_12.hex_c4.Def_BuildAid_D1
import Definitions.hex_db.hex_7d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EquivTripleProductOfIso
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdFlatten
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_CompanionTheory_Exh_sum_get_eq__123d9c3b326d (L : List (IrrGL k)) : ∑ a, (L.get a).1 = (L.map fun x => x.1).sum := by sorry

alias «CompanionTheory».«Exh».«sum_get_eq'» := P2M_CompanionTheory_Exh_sum_get_eq__123d9c3b326d
