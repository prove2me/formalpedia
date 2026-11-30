-- Prove2me | Theorems.hex_72.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_hyp_iff_fam_a168037ddd59
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_hyp_iff_fam_a168037ddd59
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:21.27526+00:00
-- url     : https://prove2.me/theorems/72dae0cf-16d1-572b-8834-d9bfc58cc7b0
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit hyp iff fam a168037ddd59: P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit hyp iff fam a168037ddd59
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit hyp iff fam a168037ddd59 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit hyp iff fam a168037ddd59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L269-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L269-L270

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
variable [DecidableEq Ψ] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_hyp_iff_fam_a168037ddd59 (X : ComponentSetting D O Lt) (hXo : D.Xo.Nonempty) (B : ℕ) (a : ℝ) :
    StokesLimit.Hyp X B a ↔ StokesLimitFam.Hyp (ComponentFamilySetting.componentFamilySetting_ofSetting X hXo) B a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«StokesLimit».«hyp_iff_fam» := P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_hyp_iff_fam_a168037ddd59
