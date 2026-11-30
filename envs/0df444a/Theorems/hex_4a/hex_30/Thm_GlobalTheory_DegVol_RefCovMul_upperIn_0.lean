-- Prove2me | Theorems.hex_4a.hex_30.Thm_GlobalTheory_DegVol_RefCovMul_upperIn_0
-- name    : GlobalTheory.DegVol.RefCovMul.upperIn_0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:58.247053+00:00
-- url     : https://prove2.me/theorems/4a305341-becd-55c8-a8ed-3342db71336a
-- title:
--   Ref Cov Mul: upper In 0
-- statement:
--   The Ref Cov Mul construction uses the upper In 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerFromCoordinatesProductLaw.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommonStabilizerFromCoordinatesProductLaw.lean#L16-L20

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_68.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerFromCoordinatesProductLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCovMul
open GlobalTheory.Amp.Swap GlobalTheory.DegVol.Swap
variable {k r j : ℕ}

theorem GlobalTheory.DegVol.RefCovMul.upperIn_0 (β : Fin r → ℕ) : upperIn β 0 = 1 := by sorry
