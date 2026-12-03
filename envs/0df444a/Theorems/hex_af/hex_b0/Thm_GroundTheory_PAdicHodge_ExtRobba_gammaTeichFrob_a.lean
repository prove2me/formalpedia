-- Prove2me | Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
-- name    : GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:46.261158+00:00
-- url     : https://prove2.me/theorems/afb043d6-6b7a-576a-b451-a5634e807c8a
-- title:
--   Ext Robba: gamma Teich Frob a
-- statement:
--   The Ext Robba construction uses the gamma Teich Frob a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLift.lean#L254-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLift.lean#L254-L254

import Mathlib
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_c2.hex_81.Def_GroundTheory_PAdicHodge_ExtRobbaLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing
open GroundTheory.PAdicHodge.ExtRobba
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable (σ : K →+* K) (hσn : ∀ x, ‖σ x‖ = ‖x‖)
variable (a : ℕ) (hσr : ∀ x : K, ‖x‖ ≤ 1 → ‖σ x - x ^ p ^ a‖ < 1)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L) (hι : ∀ a, ‖ι a‖ ≤ 1)

theorem GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a : (gammaTeichFrob p σ hσn a hσr hϖ ι hι).a = a := by sorry

attribute [defeq] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
