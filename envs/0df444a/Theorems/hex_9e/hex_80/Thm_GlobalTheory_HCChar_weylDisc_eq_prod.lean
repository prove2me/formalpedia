-- Prove2me | Theorems.hex_9e.hex_80.Thm_GlobalTheory_HCChar_weylDisc_eq_prod
-- name    : GlobalTheory.HCChar.weylDisc_eq_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:16.906368+00:00
-- url     : https://prove2.me/theorems/9e8090a8-892f-5656-a1a9-f8beb671c4d9
-- title:
--   HCChar: weyl Disc eq prod
-- statement:
--   The HCChar construction uses the weyl Disc eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacter.lean#L25-L45

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ}

theorem GlobalTheory.HCChar.weylDisc_eq_prod {x : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ} (hz : ∀ a, z a ≠ 0)
    (h : x.charpoly = ∏ a, (X - C (z a))) : weylDisc x = ∏ a, ∏ b ∈ Finset.univ.erase a, (1 - z b / z a) := by sorry
