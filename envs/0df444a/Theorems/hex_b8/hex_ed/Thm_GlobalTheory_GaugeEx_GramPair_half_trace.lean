-- Prove2me | Theorems.hex_b8.hex_ed.Thm_GlobalTheory_GaugeEx_GramPair_half_trace
-- name    : GlobalTheory.GaugeEx.GramPair.half_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:09.322798+00:00
-- url     : https://prove2.me/theorems/b8edd9b9-1064-52f0-b754-11ce39ce5205
-- title:
--   Gram Pair: half trace
-- statement:
--   The Gram Pair construction uses the half trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L79-L89

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.GaugeEx.GramPair.half_trace (h : IsCMExt F E σ) (k : R) :
    algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) (algebraMap R (R ⊗[F] E) k) = k := by sorry
