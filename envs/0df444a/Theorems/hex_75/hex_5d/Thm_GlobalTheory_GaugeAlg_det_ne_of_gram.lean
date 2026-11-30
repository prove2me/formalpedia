-- Prove2me | Theorems.hex_75.hex_5d.Thm_GlobalTheory_GaugeAlg_det_ne_of_gram
-- name    : GlobalTheory.GaugeAlg.det_ne_of_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.299278+00:00
-- url     : https://prove2.me/theorems/755d86bb-8bd9-5d83-be95-ef8b9dd06551
-- title:
--   Gauge Alg: det ne of gram
-- statement:
--   The Gauge Alg construction uses the det ne of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L120-L123

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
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
variable {E : Type} [Field E] (s : E →+* E)
variable {s}

theorem GlobalTheory.GaugeAlg.det_ne_of_gram {n : ℕ} {J P : Matrix (Fin n) (Fin n) E} (h : (cT s P * J * P).det ≠ 0) :
    P.det ≠ 0 := by sorry
