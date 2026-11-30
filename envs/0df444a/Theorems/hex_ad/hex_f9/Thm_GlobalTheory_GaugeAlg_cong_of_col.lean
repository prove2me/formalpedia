-- Prove2me | Theorems.hex_ad.hex_f9.Thm_GlobalTheory_GaugeAlg_cong_of_col
-- name    : GlobalTheory.GaugeAlg.cong_of_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:41.916056+00:00
-- url     : https://prove2.me/theorems/adf9747a-0b9c-5abb-8109-e826762755b9
-- title:
--   Gauge Alg: cong of col
-- statement:
--   The Gauge Alg construction uses the cong of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L156-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L156-L181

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

theorem GlobalTheory.GaugeAlg.cong_of_col {n : ℕ} {J R S : Matrix (Fin (n + 1)) (Fin (n + 1)) E} {a a' : E}
    {J₁ J₂ : Matrix (Fin n) (Fin n) E} (hR : R.det ≠ 0) (hS : S.det ≠ 0) (ha : a ≠ 0)
    (h1 : cT s R * J * R = blk a J₁) (h2 : cT s S * J * S = blk a' J₂)
    (h0 : ∀ i, R i 0 = S i 0) : Cong s J₁ J₂ := by sorry
