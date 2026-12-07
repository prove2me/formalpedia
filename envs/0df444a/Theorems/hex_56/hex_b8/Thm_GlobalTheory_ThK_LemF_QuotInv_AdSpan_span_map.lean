-- Prove2me | Theorems.hex_56.hex_b8.Thm_GlobalTheory_ThK_LemF_QuotInv_AdSpan_span_map
-- name    : GlobalTheory.ThK.LemF.QuotInv.AdSpan.span_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:32.178322+00:00
-- url     : https://prove2.me/theorems/56b8de8e-0552-56c7-90c6-ea4840f5f5d0
-- title:
--   Ad Span: span map
-- statement:
--   The Ad Span construction uses the span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAdelicDecomposition.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAdelicDecomposition.lean#L16-L40

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAdelicDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.AdSpan

theorem GlobalTheory.ThK.LemF.QuotInv.AdSpan.span_map {E R : Type} [CommRing E] [CommRing R] (f : E →+* R) {n n₁ : ℕ} (x y : Fin n → E)
    (ι : Matrix (Fin n) (Fin n₁) E)
    (h : ∀ e : Fin n → E, ∃ (s t : E) (u : Fin n₁ → E), e = s • x + ι *ᵥ u + t • y) (w : Fin n → R) :
    ∃ (α β : R) (z : Fin n₁ → R), w = α • (fun i => f (x i)) + ι.map f *ᵥ z + β • (fun i => f (y i)) := by sorry
