-- Prove2me | Theorems.hex_48.hex_ec.Thm_GlobalTheory_QhtUnip_form_swap_of_skew
-- name    : GlobalTheory.QhtUnip.form_swap_of_skew
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:08.236483+00:00
-- url     : https://prove2.me/theorems/48ec02c5-e8e3-5004-bac9-02d6cb11b1f8
-- title:
--   Qht Unip: form swap of skew
-- statement:
--   The Qht Unip construction uses the form swap of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L9-L16

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEq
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.form_swap_of_skew {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ e, σ (σ e) = e) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : ∀ i j, σ (J j i) = -J i j)
    (a b : Fin n → E) : σ (form σ J a b) = -form σ J b a := by sorry
