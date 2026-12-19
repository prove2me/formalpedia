-- Prove2me | Theorems.hex_87.hex_5e.Thm_P2M_CompanionTheory_Exh_swapP__b044b0c4067e
-- name    : P2M_CompanionTheory_Exh_swapP__b044b0c4067e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:51:51.076103+00:00
-- url     : https://prove2.me/theorems/875edd07-5e15-5060-b494-366664681f97
-- title:
--   P2 M Companion Theory Exh swap P  b044b0c4067e: P2 M Companion Theory Exh swap P  b044b0c4067e
-- statement:
--   The P2 M Companion Theory Exh swap P  b044b0c4067e construction uses the P2 M Companion Theory Exh swap P  b044b0c4067e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L91-L97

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

theorem P2M_CompanionTheory_Exh_swapP__b044b0c4067e (h : GlobalTheory.BZSeg.LUnlinkedComm k) : SwapP k := by sorry

alias «CompanionTheory».«Exh».«swapP'» := P2M_CompanionTheory_Exh_swapP__b044b0c4067e
