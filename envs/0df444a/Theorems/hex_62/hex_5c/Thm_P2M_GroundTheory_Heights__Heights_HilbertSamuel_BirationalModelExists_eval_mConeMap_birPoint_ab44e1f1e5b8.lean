-- Prove2me | Theorems.hex_62.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_eval_mConeMap_birPoint_ab44e1f1e5b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_eval_mConeMap_birPoint_ab44e1f1e5b8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:40.100154+00:00
-- url     : https://prove2.me/theorems/625c9d12-ef6a-588e-ae6f-856d888d6adc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists eval m Cone Map bir Point ab44e1f1e5b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists eval m Con
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists eval m Cone Map bir Point ab44e1f1e5b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists eval m Cone Map bir Point ab44e1f1e5b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L135-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L135-L148

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (P : Ideal (MRing ι)) [P.IsPrime]
variable {P}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_eval_mConeMap_birPoint_ab44e1f1e5b8 (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) (f : MRing ι) :
    eval₂ (fnField P).subtype (fun k => coordClass P ⟨k, c k⟩) (mConeMap (birPoint c hc) f) =
      aeval (coordClass P) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«eval_mConeMap_birPoint» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_eval_mConeMap_birPoint_ab44e1f1e5b8
