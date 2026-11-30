-- Prove2me | Theorems.hex_6f.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_swap_d8f77b89d08e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_swap_d8f77b89d08e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:08.862757+00:00
-- url     : https://prove2.me/theorems/6f03392c-7d44-5107-b8ba-fcd347a434d0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val swap d8f77b89d08e: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val swap d8f77b89d08e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val swap d8f77b89d08e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof mon Val swap d8f77b89d08e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L97-L109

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_swap_d8f77b89d08e (y : (Σ k, ι k) → Ω) (μ : (Σ k, ι k) → ℕ) (q p : Σ k, ι k) (h : μ q ≠ 0) :
    monVal y (swap μ q p) * y q = monVal y μ * y p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«monVal_swap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_swap_d8f77b89d08e
