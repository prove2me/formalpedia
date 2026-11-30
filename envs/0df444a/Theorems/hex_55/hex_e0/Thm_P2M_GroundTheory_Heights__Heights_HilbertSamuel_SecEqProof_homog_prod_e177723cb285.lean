-- Prove2me | Theorems.hex_55.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_prod_e177723cb285
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_prod_e177723cb285
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:09.596112+00:00
-- url     : https://prove2.me/theorems/55e0014e-9e39-5d65-b185-8a7ef6122852
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog prod e177723cb285: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog prod e177723cb285
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog prod e177723cb285 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog prod e177723cb285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L49-L57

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_prod_e177723cb285 {J : Type} (s : Finset J) (f : J → MRing ι) (d : J → K → ℕ)
    (h : ∀ j ∈ s, IsMultiHomog (f j) (d j)) : IsMultiHomog (∏ j ∈ s, f j) (∑ j ∈ s, d j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«homog_prod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_prod_e177723cb285
