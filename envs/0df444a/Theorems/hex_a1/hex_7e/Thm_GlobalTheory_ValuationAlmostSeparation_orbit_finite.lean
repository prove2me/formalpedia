-- Prove2me | Theorems.hex_a1.hex_7e.Thm_GlobalTheory_ValuationAlmostSeparation_orbit_finite
-- name    : GlobalTheory.ValuationAlmostSeparation.orbit_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:48.571984+00:00
-- url     : https://prove2.me/theorems/a17e8980-43e3-561c-aceb-1f7c40a861ce
-- title:
--   Valuation Almost Separation: orbit finite
-- statement:
--   The Valuation Almost Separation construction uses the orbit finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationAlmostEtaleTowerFixer.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationAlmostEtaleTowerFixer.lean#L16-L28

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixingStatement
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroupStatement
import Definitions.hex_bd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootFixedFieldCyclotomicTowerStatement
import Definitions.hex_8d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegralStatement
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.ValuationAlmostSeparation
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.ValuationAlmostSeparation.orbit_finite (h : IsClo p Ω) (H : Subgroup (Gal p Ω)) (s : Ω) :
    (MulAction.orbit H s).Finite := by sorry
