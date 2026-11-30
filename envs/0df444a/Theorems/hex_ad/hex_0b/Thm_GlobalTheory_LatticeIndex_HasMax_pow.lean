-- Prove2me | Theorems.hex_ad.hex_0b.Thm_GlobalTheory_LatticeIndex_HasMax_pow
-- name    : GlobalTheory.LatticeIndex.HasMax.pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:16.479129+00:00
-- url     : https://prove2.me/theorems/ad0b64d1-34f5-530b-84d8-fba01e93bfa3
-- title:
--   Has Max: pow
-- statement:
--   The Has Max construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L238-L242

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {R K Γ : Type} [CommRing R] [Field K] [Algebra R K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
variable {w}

theorem GlobalTheory.LatticeIndex.HasMax.pow (hw : ∀ r : R, w (algebraMap R K r) ≤ 1) {I : Submodule R K} {x : Γ} (h : HasMax w I x) (m : ℕ) :
    HasMax w (I ^ m) (x ^ m) := by sorry
