-- Prove2me | Theorems.hex_7f.hex_7a.Thm_GlobalTheory_PowerSeriesEvalAlgCl_isIntegral_iff_norm_le_one
-- name    : GlobalTheory.PowerSeriesEvalAlgCl.isIntegral_iff_norm_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:39:21.916132+00:00
-- url     : https://prove2.me/theorems/7f7a32f6-6ee6-51ce-be09-d81e661d1a23
-- title:
--   Power Series Eval Alg Cl: is Integral iff norm le one
-- statement:
--   The Power Series Eval Alg Cl construction uses the is Integral iff norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesRingHomPadicAlgCl.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesRingHomPadicAlgCl.lean#L13-L25

import Mathlib
import Definitions.hex_2e.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DecompSigmaOrd
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_48.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsAlgebraicPointOfGroupDeterminant
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Alg UpperTheory.V.HV
open GlobalTheory
open GlobalTheory.PowerSeriesEvalAlgCl

theorem GlobalTheory.PowerSeriesEvalAlgCl.isIntegral_iff_norm_le_one {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) :
    IsIntegral ℤ_[l] y ↔ ‖y‖ ≤ 1 := by sorry
