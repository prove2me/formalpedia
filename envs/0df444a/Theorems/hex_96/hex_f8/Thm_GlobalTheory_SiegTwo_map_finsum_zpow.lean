-- Prove2me | Theorems.hex_96.hex_f8.Thm_GlobalTheory_SiegTwo_map_finsum_zpow
-- name    : GlobalTheory.SiegTwo.map_finsum_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:54.80416+00:00
-- url     : https://prove2.me/theorems/96f8f0be-e02f-587f-9816-1f52359e86d0
-- title:
--   Sieg Two: map finsum zpow
-- statement:
--   The Sieg Two construction uses the map finsum zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitAtScaledArgumentTwoVariableExpansion.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitAtScaledArgumentTwoVariableExpansion.lean#L21-L28

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSmoothedEisensteinFxWeightOneStatement
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxCoefficientSeqOneMemSubringStatement
import Definitions.hex_24.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitAtScaledArgumentTwoVariableExpansion
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_QFam_HasQ_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model
open GlobalTheory GlobalTheory.SiegTwo

theorem GlobalTheory.SiegTwo.map_finsum_zpow {Ω : Type} [Field Ω] (ε : Ω →+* ℂ) (θ : ℤ →₀ ℤ) (w : ℤ → ℤ → ℤ) (hw : ∀ k, w k 0 = 0) (ζ : Ω)
    (g : ℤ) : ε (∑ᶠ k : ℤ, ((w k (θ k) : ℤ) : Ω) * ζ ^ (g * k)) = θ.sum fun k n => ((w k n : ℤ) : ℂ) * (ε ζ ^ g) ^ k := by sorry
