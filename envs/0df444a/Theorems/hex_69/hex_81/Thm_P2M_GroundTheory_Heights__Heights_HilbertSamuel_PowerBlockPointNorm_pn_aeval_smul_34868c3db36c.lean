-- Prove2me | Theorems.hex_69.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_smul_34868c3db36c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_smul_34868c3db36c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:46.847635+00:00
-- url     : https://prove2.me/theorems/6981851a-1494-5c4b-b9da-d25e9224b541
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval smul 34868c3db36c: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval smul 34868c3db3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval smul 34868c3db36c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Point Norm pn aeval smul 34868c3db36c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockPointNorm.lean#L84-L96

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_smul_34868c3db36c {S : Type*} [CommRing S] [Algebra ℤ S] {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a)
    (c : K → S) (v : (Σ k, ι k) → S) : aeval (fun p => c p.1 * v p) f = (∏ k, c k ^ a k) * aeval v f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockPointNorm».«pn_aeval_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_smul_34868c3db36c
