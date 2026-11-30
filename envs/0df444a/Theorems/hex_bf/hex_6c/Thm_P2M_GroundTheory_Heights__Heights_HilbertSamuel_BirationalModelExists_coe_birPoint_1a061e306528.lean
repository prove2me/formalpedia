-- Prove2me | Theorems.hex_bf.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_birPoint_1a061e306528
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_birPoint_1a061e306528
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:40.474284+00:00
-- url     : https://prove2.me/theorems/bf6c6925-8652-5a67-b848-bcc117eeccd5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe bir Point 1a061e306528: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe bir Point 1a061e30
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe bir Point 1a061e306528 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe bir Point 1a061e306528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L116-L117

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_birPoint_1a061e306528 (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) (p : Σ k, ι k) :
    (birPoint c hc p : FractionRing (MRing ι ⧸ P)) = coordClass P p / coordClass P ⟨p.1, c p.1⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«coe_birPoint» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_birPoint_1a061e306528
