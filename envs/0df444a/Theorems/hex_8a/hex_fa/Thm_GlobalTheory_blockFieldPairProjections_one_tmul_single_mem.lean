-- Prove2me | Theorems.hex_8a.hex_fa.Thm_GlobalTheory_blockFieldPairProjections_one_tmul_single_mem
-- name    : GlobalTheory.blockFieldPairProjections.one_tmul_single_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:55:52.65937+00:00
-- url     : https://prove2.me/theorems/8afa6c21-f732-5be1-baaf-4eff5086aa58
-- title:
--   block Field Pair Projections: one tmul single mem
-- statement:
--   The block Field Pair Projections construction uses the one tmul single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L235-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L235-L240

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.blockFieldPairProjections.one_tmul_single_mem {v : HeightOneSpectrum (𝓞 L⁺)} {a : v.adicCompletion L⁺}
    (ha : a ∈ v.adicCompletionIntegers L⁺) : (1 : L) ⊗ₜ[L⁺] single v a ∈ ALint L := by sorry
