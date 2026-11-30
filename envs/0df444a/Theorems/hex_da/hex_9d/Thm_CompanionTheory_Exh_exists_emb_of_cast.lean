-- Prove2me | Theorems.hex_da.hex_9d.Thm_CompanionTheory_Exh_exists_emb_of_cast
-- name    : CompanionTheory.Exh.exists_emb_of_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:57:06.066214+00:00
-- url     : https://prove2.me/theorems/da9d6585-7cb1-475c-8afe-cbdd78b3e101
-- title:
--   Exh: exists emb of cast
-- statement:
--   The Exh construction uses the exists emb of cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtDec.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtDec.lean#L20-L27

import Definitions.hex_78.hex_e9.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDefs
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_67.hex_7e.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Exh.exists_emb_of_cast {h h' N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin N) k) V) (e : h = h') (x : Fin h → IrrGL k) (y : Fin h' → IrrGL k)
    (hxy : ∀ i, x i = y (Fin.cast e i)) (hd : ∑ a, (x a).1 = N) (f : τ.IntertwiningMap (prodIrr x hd))
    (hf : Function.Injective f) :
    ∃ hd' : ∑ a, (y a).1 = N, ∃ g : τ.IntertwiningMap (prodIrr y hd'), Function.Injective g := by sorry
