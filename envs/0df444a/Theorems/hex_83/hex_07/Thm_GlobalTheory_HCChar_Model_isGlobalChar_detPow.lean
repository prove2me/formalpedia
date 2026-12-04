-- Prove2me | Theorems.hex_83.hex_07.Thm_GlobalTheory_HCChar_Model_isGlobalChar_detPow
-- name    : GlobalTheory.HCChar.Model.isGlobalChar_detPow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:58.600924+00:00
-- url     : https://prove2.me/theorems/8307d63f-690b-573e-b20f-0b2c1d8f931d
-- title:
--   Model: is Global Char det Pow
-- statement:
--   The Model construction uses the is Global Char det Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L17-L43

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.FlagMeas.Model (e2 W2)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar GlobalTheory.HCChar.Model

theorem GlobalTheory.HCChar.Model.isGlobalChar_detPow {n : ℕ} (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (m : ℤ)
    (h : IsURepOn (UJset ε) (detPow n m)) : IsGlobalChar μ (ujRep h) fun g => (ujMat ε g).det ^ m := by sorry
