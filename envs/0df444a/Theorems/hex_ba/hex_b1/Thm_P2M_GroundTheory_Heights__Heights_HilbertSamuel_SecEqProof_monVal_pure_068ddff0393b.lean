-- Prove2me | Theorems.hex_ba.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_pure_068ddff0393b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_pure_068ddff0393b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:30.545341+00:00
-- url     : https://prove2.me/theorems/bab1976d-2523-58ec-a663-2a7e77d62c9e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val pure 068ddff0393b: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val pure 068ddff0393b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val pure 068ddff0393b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val pure 068ddff0393b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L114-L118

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K] [∀ k, DecidableEq (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_pure_068ddff0393b (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (a : K → ℕ) :
    monVal y (pure c a).1 = ∏ k, y ⟨k, c k⟩ ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«monVal_pure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_pure_068ddff0393b
