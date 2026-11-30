-- Prove2me | Theorems.hex_7e.hex_21.Thm_GlobalTheory_GaugeEx_GramPair_sigR_sigR
-- name    : GlobalTheory.GaugeEx.GramPair.sigR_sigR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:46:41.391046+00:00
-- url     : https://prove2.me/theorems/7e21deec-fdfe-5973-a3f7-becc8c72aeb9
-- title:
--   Gram Pair: sig R sig R
-- statement:
--   The Gram Pair construction uses the sig R sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L61-L67

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.GaugeEx.GramPair.sigR_sigR (h : IsCMExt F E σ) (z : R ⊗[F] E) : sigR R σ (sigR R σ z) = z := by sorry
