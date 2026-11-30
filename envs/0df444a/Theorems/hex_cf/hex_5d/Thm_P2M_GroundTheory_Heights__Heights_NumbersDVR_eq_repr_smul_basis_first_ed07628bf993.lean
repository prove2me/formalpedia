-- Prove2me | Theorems.hex_cf.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_repr_smul_basis_first_ed07628bf993
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_repr_smul_basis_first_ed07628bf993
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:53:26.203695+00:00
-- url     : https://prove2.me/theorems/cf5d5169-3152-503a-94cc-c01c08d41594
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eq repr smul basis first ed07628bf993: P2 M Ground Theory Heights  Heights Numbers DVR eq repr smul basis first ed07628bf993
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eq repr smul basis first ed07628bf993 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eq repr smul basis first ed07628bf993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L38-L49

import Mathlib
import Definitions.hex_f0.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosureBirational
import Definitions.hex_d1.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_repr_smul_basis_first_ed07628bf993 {Ω : Type*} [Field Ω] {N : ℕ} {E : Type*} [AddCommGroup E] [Module Ω E]
    (w : Module.Basis (Fin N) Ω E) (h0 : 0 < N) (v : E)
    (hv : ∀ j : Fin N, (⟨0, h0⟩ : Fin N) < j → w.repr v j = 0) :
    v = w.repr v ⟨0, h0⟩ • w ⟨0, h0⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eq_repr_smul_basis_first» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_repr_smul_basis_first_ed07628bf993
