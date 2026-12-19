-- Prove2me | Theorems.hex_b6.hex_b7.Thm_GlobalTheory_BCen_SuppEmbed_exists_embedding_prodIrr_support
-- name    : GlobalTheory.BCen.SuppEmbed.exists_embedding_prodIrr_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:21:00.568818+00:00
-- url     : https://prove2.me/theorems/b6b77539-7c06-5d0e-b8d9-13a37f2b68b7
-- title:
--   Supp Embed: exists embedding prod Irr support
-- statement:
--   The Supp Embed construction uses the exists embedding prod Irr support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEmbeddingProdIrrSupport.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEmbeddingProdIrrSupport.lean#L12-L24

import Mathlib
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRegularOne
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInjectiveOfSubsingleton
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbeddingProdIrrSupport
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel GlobalTheory.BCen
open GlobalTheory GlobalTheory.BCen GlobalTheory.BCen.SuppEmbed

theorem GlobalTheory.BCen.SuppEmbed.exists_embedding_prodIrr_support : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible →
    ∃ (t : ℕ) (x : Fin t → IrrGL k) (hx : ∑ a, (x a).1 = n) (φ : π.IntertwiningMap (prodIrr x hx)),
      (∀ a, (x a).IsCusp) ∧ Function.Injective φ ∧ ∀ s, HasSupport π s ↔ Finset.univ.val.map x = s := by sorry
