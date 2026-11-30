-- Prove2me | Theorems.hex_b2.hex_6e.Thm_GlobalTheory_GaugeAlg_gram_consCol
-- name    : GlobalTheory.GaugeAlg.gram_consCol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:41.580002+00:00
-- url     : https://prove2.me/theorems/b26e6b0e-9d56-5228-834a-eb0e9a338da4
-- title:
--   Gauge Alg: gram cons Col
-- statement:
--   The Gauge Alg construction uses the gram cons Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L522-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L522-L542

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.GaugeAlg.gram_consCol (hs : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    {x : Fin 1 → Fin (n + 1) → E} {a : F} {B : Matrix (Fin (n + 1)) (Fin n) E}
    {J' : Matrix (Fin n) (Fin n) E} (h : StepData σ J x a B J') :
    (consCol x B).det ≠ 0 ∧
      cT (σ : E →+* E) (consCol x B) * J * consCol x B = blk (algebraMap F E a) J' := by sorry
