-- Prove2me | Theorems.hex_6b.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:37.344855+00:00
-- url     : https://prove2.me/theorems/6bb9daac-99e0-5217-abb6-6cca43b576bf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe aeval bir Point 7d1dfcf3360e: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe aeval bir Po
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe aeval bir Point 7d1dfcf3360e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists coe aeval bir Point 7d1dfcf3360e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L119-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L119-L129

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) {g : MRing ι} {a : K → ℕ}
    (hg : IsMultiHomog g a) :
    ((aeval (birPoint c hc) g : fnField P) : FractionRing (MRing ι ⧸ P)) =
      aeval (coordClass P) g * ∏ k, (coordClass P ⟨k, c k⟩)⁻¹ ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«coe_aeval_birPoint» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_coe_aeval_birPoint_7d1dfcf3360e
