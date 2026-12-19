-- Prove2me | Theorems.hex_82.hex_cb.Thm_P2M_CompanionTheory_Exh_refineP__f2723f7500e0
-- name    : P2M_CompanionTheory_Exh_refineP__f2723f7500e0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:51:13.05039+00:00
-- url     : https://prove2.me/theorems/82cb7b60-4e01-5dff-80ec-eaee4b511cca
-- title:
--   P2 M Companion Theory Exh refine P  f2723f7500e0: P2 M Companion Theory Exh refine P  f2723f7500e0
-- statement:
--   The P2 M Companion Theory Exh refine P  f2723f7500e0 construction uses the P2 M Companion Theory Exh refine P  f2723f7500e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L85-L88

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Definitions.hex_d7.hex_7b.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidGen
import Definitions.hex_94.hex_e4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidExact
import Definitions.hex_db.hex_7d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EquivTripleProductOfIso
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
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
open GlobalTheory.LocGL.ProjLine (quot quotMk)
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

variable (k)

theorem P2M_CompanionTheory_Exh_refineP__f2723f7500e0 : RefineP k := by sorry

alias «CompanionTheory».«Exh».«refineP'» := P2M_CompanionTheory_Exh_refineP__f2723f7500e0
