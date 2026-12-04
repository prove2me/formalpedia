-- Prove2me | Theorems.hex_4d.hex_3b.Thm_GlobalTheory_QhtUnip_form_cols
-- name    : GlobalTheory.QhtUnip.form_cols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:04:33.639671+00:00
-- url     : https://prove2.me/theorems/4d3bb85d-4cbf-53b0-83a6-e2248834c09b
-- title:
--   Qht Unip: form cols
-- statement:
--   The Qht Unip construction uses the form cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean#L18-L25

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.QhtUnip.form_cols {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n k : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin k) E) (a b : Fin k) :
    form σ J (fun r => ι r a) (fun r => ι r b) = (ιᵀ * J * ι.map σ) a b := by sorry
