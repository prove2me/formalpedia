-- Prove2me | Theorems.hex_a8.hex_6b.Thm_GlobalTheory_GramAdapted_form_swap
-- name    : GlobalTheory.GramAdapted.form_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:54:06.762317+00:00
-- url     : https://prove2.me/theorems/a86b4911-2a6e-5fef-9c0f-5321113c0e34
-- title:
--   Gram Adapted: form swap
-- statement:
--   The Gram Adapted construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrix.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairSplittingMatrix.lean#L17-L24

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrix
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.GramAdapted

theorem GlobalTheory.GramAdapted.form_swap {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {k : ℕ}
    (J : Matrix (Fin k) (Fin k) E) (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (u v : Fin k → E) :
    form σ J v u = σ (form σ J u v) := by sorry
