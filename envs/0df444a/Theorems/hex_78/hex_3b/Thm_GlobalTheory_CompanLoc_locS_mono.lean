-- Prove2me | Theorems.hex_78.hex_3b.Thm_GlobalTheory_CompanLoc_locS_mono
-- name    : GlobalTheory.CompanLoc.locS_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:35:27.65449+00:00
-- url     : https://prove2.me/theorems/783b37da-3ef0-5f65-a503-f696e107ab6b
-- title:
--   Compan Loc: loc S mono
-- statement:
--   The Compan Loc construction uses the loc S mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L11-L14

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.CompanLoc.locS_mono {W : Type*} [AddCommGroup W] [Module (𝓞 E) W] (S : Submonoid (𝓞 E)) {M M₁ : Submodule (𝓞 E) W}
    (h : M ≤ M₁) : Formalism.HermitianLatticesTheory.locS S M ≤ Formalism.HermitianLatticesTheory.locS S M₁ := by sorry
