-- Prove2me | Theorems.hex_57.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isArithVar_comap_rename_sigma_74229bcfb115
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isArithVar_comap_rename_sigma_74229bcfb115
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:00:07.948257+00:00
-- url     : https://prove2.me/theorems/57ededda-5c5a-55e9-9257-749e41a922eb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Arith Var comap rename sigma 74229bcfb115: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Arith Var comap r
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Arith Var comap rename sigma 74229bcfb115 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Arith Var comap rename sigma 74229bcfb115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L37-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L37-L72

import Mathlib
import Definitions.hex_ab.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isArithVar_comap_rename_sigma_74229bcfb115 (e : ∀ k, ι k ≃ ι' k) {P : Ideal (MRing ι')} {d : ℕ}
    (hP : IsArithVar P d) :
    IsArithVar (P.comap (rename (Equiv.sigmaCongrRight e) : MRing ι →ₐ[ℤ] MRing ι')) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZArithVar».«isArithVar_comap_rename_sigma» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isArithVar_comap_rename_sigma_74229bcfb115
