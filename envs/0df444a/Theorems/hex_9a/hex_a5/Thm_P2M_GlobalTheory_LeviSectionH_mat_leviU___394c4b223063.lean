-- Prove2me | Theorems.hex_9a.hex_a5.Thm_P2M_GlobalTheory_LeviSectionH_mat_leviU___394c4b223063
-- name    : P2M_GlobalTheory_LeviSectionH_mat_leviU___394c4b223063
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:36.171327+00:00
-- url     : https://prove2.me/theorems/9aa55e5c-0af6-5b5d-8051-7977cce1e8f8
-- title:
--   P2 M Global Theory Levi Section H mat levi U   394c4b223063: P2 M Global Theory Levi Section H mat levi U   394c4b223063
-- statement:
--   The P2 M Global Theory Levi Section H mat levi U   394c4b223063 construction uses the P2 M Global Theory Levi Section H mat levi U   394c4b223063 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosed.lean#L225-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosed.lean#L225-L233

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.LeviSectionH
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {x y : Fin n → E} (hσ : ∀ e, σ (σ e) = e) (hJ : ∀ i j, σ (J j i) = J i j)
  (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
include hσ hJ hxx hyy hxy

theorem P2M_GlobalTheory_LeviSectionH_mat_leviU___394c4b223063 {m : ℕ} (ι : Matrix (Fin n) (Fin m) E)
    (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) (t : (AE F E)ˣ) :
    mat (leviU x y hσ hJ hxx hyy hxy t) * incM F ι = incM F ι := by sorry

alias «GlobalTheory».«LeviSectionH».«mat_leviU_ι» := P2M_GlobalTheory_LeviSectionH_mat_leviU___394c4b223063
