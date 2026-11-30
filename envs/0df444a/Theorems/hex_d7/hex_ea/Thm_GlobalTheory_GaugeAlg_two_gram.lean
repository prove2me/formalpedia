-- Prove2me | Theorems.hex_d7.hex_ea.Thm_GlobalTheory_GaugeAlg_two_gram
-- name    : GlobalTheory.GaugeAlg.two_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.510289+00:00
-- url     : https://prove2.me/theorems/d7ea8e61-ee55-5e00-a02e-6937ab4535cd
-- title:
--   Gauge Alg: two gram
-- statement:
--   The Gauge Alg construction uses the two gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L125-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L125-L146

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

theorem GlobalTheory.GaugeAlg.two_gram {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {a b a' b' p q r u : E}
    (h1 : s p * a * p + s r * b * r = a') (h2 : s p * a * q + s r * b * u = 0)
    (h3 : s q * a * p + s u * b * r = 0) (h4 : s q * a * q + s u * b * u = b') :
    cT s (two p q r u) * blk a (blk b J) * two p q r u = blk a' (blk b' J) := by sorry
