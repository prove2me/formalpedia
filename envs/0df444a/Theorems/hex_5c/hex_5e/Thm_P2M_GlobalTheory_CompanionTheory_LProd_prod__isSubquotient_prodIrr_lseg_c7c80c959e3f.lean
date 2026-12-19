-- Prove2me | Theorems.hex_5c.hex_5e.Thm_P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_prodIrr_lseg_c7c80c959e3f
-- name    : P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_prodIrr_lseg_c7c80c959e3f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:32.128689+00:00
-- url     : https://prove2.me/theorems/5c5eda53-d354-5a04-93a2-393250fbed81
-- title:
--   P2 M Global Theory Companion Theory LProd prod  is Subquotient prod Irr lseg c7c80c959e3f: P2 M Global Theory Companion Theory LProd prod  is Subquotient prod Irr lseg c7c80c959e3f
-- statement:
--   The P2 M Global Theory Companion Theory LProd prod  is Subquotient prod Irr lseg c7c80c959e3f construction uses the P2 M Global Theory Companion Theory LProd prod  is Subquotient prod Irr lseg c7c80c959e3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductLanglandsSubquotientSegments.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductLanglandsSubquotientSegments.lean#L38-L47

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_54.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspProdIrr
import Definitions.hex_76.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductLanglandsSubquotientSegments
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_prodIrr_lseg_c7c80c959e3f : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL), ∀ (𝔪 𝔫 : Multiset (Segment k)) (a b : IrrGL k), IsL 𝔪 a.rep → IsL 𝔫 b.rep → ∃ (h : ℕ) (z : Fin h → IrrGL k) (Δ : Fin h → Segment k) (hd : ∑ i, (z i).1 = a.1 + b.1), (∀ i, IsLSeg (Δ i) (z i).rep) ∧ Finset.univ.val.map Δ = 𝔪 + 𝔫 ∧ IsSubquotient (prod₂ a.rep b.rep) (prodIrr z hd) := by sorry

alias «GlobalTheory».«CompanionTheory».«LProd».«prod₂_isSubquotient_prodIrr_lseg» := P2M_GlobalTheory_CompanionTheory_LProd_prod__isSubquotient_prodIrr_lseg_c7c80c959e3f
