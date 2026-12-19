-- Prove2me | Theorems.hex_55.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_append_3ea0cfa60811
-- name    : P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_append_3ea0cfa60811
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:21.317534+00:00
-- url     : https://prove2.me/theorems/55755ecd-e77f-5416-905e-1d324f1aa635
-- title:
--   P2 M Global Theory Companion Theory LProd prod  is Subquotient append 3ea0cfa60811: P2 M Global Theory Companion Theory LProd prod  is Subquotient append 3ea0cfa60811
-- statement:
--   The P2 M Global Theory Companion Theory LProd prod  is Subquotient append 3ea0cfa60811 construction uses the P2 M Global Theory Companion Theory LProd prod  is Subquotient append 3ea0cfa60811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductLanglandsSubquotientSegments.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductLanglandsSubquotientSegments.lean#L27-L34

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_54.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspProdIrr
import Definitions.hex_76.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductLanglandsSubquotientSegments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_append_3ea0cfa60811 {r t p q : ℕ} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) U) (ρ : Representation ℂ (GL (Fin t) k) W)
    (x : Fin p → IrrGL k) (y : Fin q → IrrGL k) (hx : ∑ a, (x a).1 = r) (hy : ∑ a, (y a).1 = t)
    (hd : ∑ i, (Fin.append x y i).1 = r + t) (h₁ : IsSubquotient σ (prodIrr x hx))
    (h₂ : IsSubquotient ρ (prodIrr y hy)) : IsSubquotient (prod₂ σ ρ) (prodIrr (Fin.append x y) hd) := by sorry

alias «GlobalTheory».«CompanionTheory».«LProd».«prod₂_isSubquotient_append» := P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_append_3ea0cfa60811
