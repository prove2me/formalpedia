-- Prove2me | Theorems.hex_81.hex_41.Thm_GlobalTheory_SplitLift_compAt_Ep
-- name    : GlobalTheory.SplitLift.compAt_Ep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:37:20.888825+00:00
-- url     : https://prove2.me/theorems/8141a72e-d3fe-5fb8-9c2c-fe71e030bf09
-- title:
--   Split Lift: comp At Ep
-- statement:
--   The Split Lift construction uses the comp At Ep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L171-L173

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.SplitLift.compAt_Ep (s : SplitPlace L) (δ : L) {w : HeightOneSpectrum (𝓞 L⁺)} (hw : w ≠ s.v) :
    compAt L w (Ep s δ) = 0 := by sorry
