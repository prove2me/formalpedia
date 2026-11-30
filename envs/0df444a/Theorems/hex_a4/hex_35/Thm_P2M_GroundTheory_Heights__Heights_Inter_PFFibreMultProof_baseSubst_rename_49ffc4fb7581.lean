-- Prove2me | Theorems.hex_a4.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_rename_49ffc4fb7581
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_rename_49ffc4fb7581
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:30:07.240687+00:00
-- url     : https://prove2.me/theorems/a43572dc-5f63-448e-961a-7c3bc3bcb9d8
-- title:
--   P2 M Ground Theory Heights  Heights Inter PFFibre Mult Proof base Subst rename 49ffc4fb7581: P2 M Ground Theory Heights  Heights Inter PFFibre Mult Proof base Subst rename 49ffc4fb7581
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter PFFibre Mult Proof base Subst rename 49ffc4fb7581 construction uses the P2 M Ground Theory Heights  Heights Inter PFFibre Mult Proof base Subst rename 49ffc4fb7581 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFFibreMult.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFFibreMult.lean#L34-L48

import Mathlib
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_66.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')}
omit [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_rename_49ffc4fb7581 (hv : IsBlockMap κ v) (G : GenFibre v P') (t : MRing ι) :
    baseSubst κ G (rename v t) = C (aeval G.x t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PFFibreMultProof».«baseSubst_rename» := P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_rename_49ffc4fb7581
