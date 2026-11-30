-- Prove2me | Theorems.hex_91.hex_8b.Thm_GlobalTheory_StepLoc_exp_conj_mul
-- name    : GlobalTheory.StepLoc.exp_conj_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:12:48.844275+00:00
-- url     : https://prove2.me/theorems/918b1440-3af5-52ae-beac-481c0dca1263
-- title:
--   Step Loc: exp conj mul
-- statement:
--   The Step Loc construction uses the exp conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepSpaceProps.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StepSpaceProps.lean#L45-L55

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpaceProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.StepLoc
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.StepLoc.exp_conj_mul {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    NormedSpace.exp (t • (g * X * gᴴ)) * g = g * NormedSpace.exp (t • X) := by sorry
