-- Prove2me | Theorems.hex_62.hex_57.Thm_GlobalTheory_ThK_LemF_QuotInv_AdSpan_adelic_span
-- name    : GlobalTheory.ThK.LemF.QuotInv.AdSpan.adelic_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:05.07528+00:00
-- url     : https://prove2.me/theorems/6257df11-3d8b-516c-9942-62224ba750a3
-- title:
--   Ad Span: adelic span
-- statement:
--   The Ad Span construction uses the adelic span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAdelicDecomposition.lean#L42-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAdelicDecomposition.lean#L42-L64

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAdelicDecomposition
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

theorem GlobalTheory.ThK.LemF.QuotInv.AdSpan.adelic_span : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ : ℕ), Y.L.IsLattice E →
    H.IsAdapted σ B Y Y₁ i₀ i₁ → ∀ w : Fin n → AE F E, ∃ (α β : AE F E) (z : Fin n₁ → AE F E),
      w = α • incV F H.x + incM F H.ι *ᵥ z + β • incV F H.y := by sorry
