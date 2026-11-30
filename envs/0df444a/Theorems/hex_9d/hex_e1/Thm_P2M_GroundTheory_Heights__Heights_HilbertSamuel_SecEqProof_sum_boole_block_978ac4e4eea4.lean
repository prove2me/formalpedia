-- Prove2me | Theorems.hex_9d.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_sum_boole_block_978ac4e4eea4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_sum_boole_block_978ac4e4eea4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:42.567513+00:00
-- url     : https://prove2.me/theorems/9de122fd-f463-54f1-810b-42f081a29fdd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof sum boole block 978ac4e4eea4: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof sum boole block 978ac4e4eea4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof sum boole block 978ac4e4eea4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof sum boole block 978ac4e4eea4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L78-L82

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_sum_boole_block_978ac4e4eea4 (k : K) (i₀ : ι k) (k' : K) :
    ∑ i : ι k', (if (⟨k, i₀⟩ : Σ k, ι k) = ⟨k', i⟩ then 1 else 0) = if k = k' then 1 else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«sum_boole_block» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_sum_boole_block_978ac4e4eea4
