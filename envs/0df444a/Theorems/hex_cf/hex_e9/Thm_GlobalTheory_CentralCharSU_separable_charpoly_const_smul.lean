-- Prove2me | Theorems.hex_cf.hex_e9.Thm_GlobalTheory_CentralCharSU_separable_charpoly_const_smul
-- name    : GlobalTheory.CentralCharSU.separable_charpoly_const_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:27.214174+00:00
-- url     : https://prove2.me/theorems/cfe9bd95-6c7e-5459-88fb-53c8666e5589
-- title:
--   Central Char SU: separable charpoly const smul
-- statement:
--   The Central Char SU construction uses the separable charpoly const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L15-L40

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.CentralCharSU
attribute [local instance] GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special

theorem GlobalTheory.CentralCharSU.separable_charpoly_const_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : B.charpoly.Separable) : (c • B).charpoly.Separable := by sorry
