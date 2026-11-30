-- Prove2me | Theorems.hex_99.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:52.236441+00:00
-- url     : https://prove2.me/theorems/999a53e0-3655-4cda-87ce-d51dadde2761
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval eq eval m Cone Map 09679deb91e9: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval eq eval m C
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval eq eval m Cone Map 09679deb91e9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section aeval eq eval m Cone Map 09679deb91e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L111-L116

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9 (f : MRing ι) :
    aeval y f = MvPolynomial.eval (fun _ : K => (1 : Ω)) (mConeMap y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«aeval_eq_eval_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_eval_mConeMap_09679deb91e9
