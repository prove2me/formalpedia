-- Prove2me | Theorems.hex_b9.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_proof_ff2de5e1b327
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_proof_ff2de5e1b327
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:32:26.635492+00:00
-- url     : https://prove2.me/theorems/b91c8416-b6f6-44a6-982d-3bc728f54d92
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound proof ff2de5e1b327: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound proof ff2de5e1b327
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound proof ff2de5e1b327 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Prime Bound proof ff2de5e1b327 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L60-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPrimeBound.lean#L60-L132

import Mathlib
import Definitions.hex_40.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPrimeBound
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPrimeBound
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_proof_ff2de5e1b327 (hG : PullFormsGeneric.Statement) (hN : NormFormGaussBound.Statement)
    (hC : ChartPrimePowerInverse.Statement) : FibreNormPrimeBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPrimeBound».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPrimeBound_proof_ff2de5e1b327
