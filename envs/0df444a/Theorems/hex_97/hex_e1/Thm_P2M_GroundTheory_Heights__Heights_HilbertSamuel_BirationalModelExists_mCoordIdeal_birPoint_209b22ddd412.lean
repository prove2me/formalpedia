-- Prove2me | Theorems.hex_97.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:41.791995+00:00
-- url     : https://prove2.me/theorems/97e17266-c4dc-5944-b2f7-4e399a02384c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists m Coord Ideal bir Point 209b22ddd412: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists m Coord Idea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists m Coord Ideal bir Point 209b22ddd412 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists m Coord Ideal bir Point 209b22ddd412 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L150-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L150-L172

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412 (hP : IsMultiHomogIdeal P) (c : ∀ k, ι k)
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) : mCoordIdeal (birPoint c hc) = P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«mCoordIdeal_birPoint» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_mCoordIdeal_birPoint_209b22ddd412
