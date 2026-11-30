-- Prove2me | Theorems.hex_7c.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspMean_iff_fam_920f76b656a5
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspMean_iff_fam_920f76b656a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:22.413168+00:00
-- url     : https://prove2.me/theorems/7c388f05-0b52-547a-877a-51cecae2fa97
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Mean iff fam 920f76b656a5: P2 M Ground Theory Heights  Heights Nine Statements Cusp Mean iff fam 920f76b656a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Mean iff fam 920f76b656a5 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Mean iff fam 920f76b656a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L265-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L265-L266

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspMean_iff_fam_920f76b656a5 (Cu : ℝ) (X : ComponentSetting D O Lt) (hXo : D.Xo.Nonempty) :
    CuspMean Cu X ↔ CuspMeanFam Cu (ComponentFamilySetting.componentFamilySetting_ofSetting X hXo) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspMean».«iff_fam» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspMean_iff_fam_920f76b656a5
