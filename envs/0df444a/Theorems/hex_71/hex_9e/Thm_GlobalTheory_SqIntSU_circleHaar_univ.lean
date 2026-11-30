-- Prove2me | Theorems.hex_71.hex_9e.Thm_GlobalTheory_SqIntSU_circleHaar_univ
-- name    : GlobalTheory.SqIntSU.circleHaar_univ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:08:44.260558+00:00
-- url     : https://prove2.me/theorems/719e88da-c351-5e77-b548-0dbb50c38b56
-- title:
--   Sq Int SU: circle Haar univ
-- statement:
--   The Sq Int SU construction uses the circle Haar univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean#L161-L163

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special
attribute [local instance] circleHaar_isHaar

theorem GlobalTheory.SqIntSU.circleHaar_univ : circleHaar Set.univ = 1 := by sorry
