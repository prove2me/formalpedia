-- Prove2me | Theorems.hex_8d.hex_0e.Thm_CompanionTheory_Exh_emb_pr_iff
-- name    : CompanionTheory.Exh.emb_pr_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:51:04.707722+00:00
-- url     : https://prove2.me/theorems/8d0ed006-661a-5c91-b383-88db1f8432d2
-- title:
--   Exh: emb pr iff
-- statement:
--   The Exh construction uses the emb pr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/EmbeddingMiddleFactorTriple.lean#L45-L46

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Definitions.hex_d7.hex_7b.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidGen
import Definitions.hex_94.hex_e4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidExact
import Definitions.hex_db.hex_7d.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EquivTripleProductOfIso
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one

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
unseal GlobalTheory.ProdFlatten.one GlobalTheory.ProdFlatten.two GlobalTheory.ProdFlatten.mp GlobalTheory.ProdFlatten.pr GlobalTheory.ProdFlatten.Iso GlobalTheory.ProdFlatten.Sm
attribute [local semireducible] Emb Sq FL

theorem CompanionTheory.Exh.emb_pr_iff (x : IrrGL k) {a : ℕ} (z : Fin a → IrrGL k) (hd : ∑ i, (z i).1 = x.1) :
    Emb (one x) (pr z hd) ↔ ∃ f : x.rep.IntertwiningMap (prodIrr z hd), Function.Injective f := by sorry
