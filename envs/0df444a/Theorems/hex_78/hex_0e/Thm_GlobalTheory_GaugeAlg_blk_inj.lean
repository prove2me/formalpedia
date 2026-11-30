-- Prove2me | Theorems.hex_78.hex_0e.Thm_GlobalTheory_GaugeAlg_blk_inj
-- name    : GlobalTheory.GaugeAlg.blk_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:42.523014+00:00
-- url     : https://prove2.me/theorems/780ec0b9-7857-5942-9be8-2fd560a1ece0
-- title:
--   Gauge Alg: blk inj
-- statement:
--   The Gauge Alg construction uses the blk inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L57-L59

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
variable {n : ℕ} (a b : E) (J K : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.GaugeAlg.blk_inj {a b : E} {J K : Matrix (Fin n) (Fin n) E} (h : blk a J = blk b K) : a = b ∧ J = K := by sorry
