-- Prove2me | Theorems.hex_ce.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_Nz_958afe6a948c
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_Nz_958afe6a948c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:21.320204+00:00
-- url     : https://prove2.me/theorems/cef3bd65-ab53-5e58-b8de-ae04e8162bb0
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data Nz 958afe6a948c: P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data Nz 958afe6a948c
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data Nz 958afe6a948c construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data Nz 958afe6a948c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L127-L127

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
variable {D : ComponentData II Ψ K ι Ω E} {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_Nz_958afe6a948c (Cd : CuspData D O abelian₂) : (CuspDataOn.ofCuspData Cd).Nz = Cd.Nz := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspDataOn».«ofCuspData_Nz» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_Nz_958afe6a948c
