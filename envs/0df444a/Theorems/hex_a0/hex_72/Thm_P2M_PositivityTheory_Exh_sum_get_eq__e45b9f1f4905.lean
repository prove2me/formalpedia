-- Prove2me | Theorems.hex_a0.hex_72.Thm_P2M_PositivityTheory_Exh_sum_get_eq__e45b9f1f4905
-- name    : P2M_PositivityTheory_Exh_sum_get_eq__e45b9f1f4905
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:41.995785+00:00
-- url     : https://prove2.me/theorems/a072575f-6b8e-5988-967c-b64be4e77479
-- title:
--   P2 M Positivity Theory Exh sum get eq  e45b9f1f4905: P2 M Positivity Theory Exh sum get eq  e45b9f1f4905
-- statement:
--   The P2 M Positivity Theory Exh sum get eq  e45b9f1f4905 construction uses the P2 M Positivity Theory Exh sum get eq  e45b9f1f4905 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EquivTripleProductOfIso.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EquivTripleProductOfIso.lean#L28-L34

import Mathlib
import Definitions.hex_ff.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidDefs
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_36.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EquivTripleProductOfIso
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
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Exh_sum_get_eq__e45b9f1f4905 (L : List (IrrGL k)) : ∑ a, (L.get a).1 = (L.map fun x => x.1).sum := by sorry

alias «PositivityTheory».«Exh».«sum_get_eq'» := P2M_PositivityTheory_Exh_sum_get_eq__e45b9f1f4905
