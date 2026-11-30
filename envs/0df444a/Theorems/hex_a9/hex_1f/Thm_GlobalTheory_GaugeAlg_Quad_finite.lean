-- Prove2me | Theorems.hex_a9.hex_1f.Thm_GlobalTheory_GaugeAlg_Quad_finite
-- name    : GlobalTheory.GaugeAlg.Quad.finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.768685+00:00
-- url     : https://prove2.me/theorems/a91fdcb2-1f78-58c2-9a3e-46b3dd877594
-- title:
--   Quad: finite
-- statement:
--   The Quad construction uses the finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L258-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L258-L273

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
variable {E : Type} [Field E] [CharZero E] {s : E →+* E}

theorem GlobalTheory.GaugeAlg.Quad.finite {V : Type} [AddCommGroup V] [Module E V] {g : V → E} (h : Quad g) {u v : V}
    (huv : g u ≠ 0 ∨ g v ≠ 0) : {t : ℕ | g (u + (t : E) • v) = 0}.Finite := by sorry
