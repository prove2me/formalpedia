-- Prove2me | Theorems.hex_7e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResFibreFinite_resW_injOn_d99cf9f5d8b5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResFibreFinite_resW_injOn_d99cf9f5d8b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T16:17:29.318554+00:00
-- url     : https://prove2.me/theorems/7eed196a-8f8f-4bd6-8098-9a5ef83959c0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Fibre Finite res W inj On d99cf9f5d8b5: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Fibre Finite res W inj On d99c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Fibre Finite res W inj On d99cf9f5d8b5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Fibre Finite res W inj On d99cf9f5d8b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreFinite.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreFinite.lean#L55-L66

import Mathlib
import Definitions.hex_2a.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreFinite
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_82.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreFinite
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResFibreFinite
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResFibreFinite_resW_injOn_d99cf9f5d8b5 (R : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.Res ι W e)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) :
    Set.InjOn (resW R Ψ)
      {x | R.pt x ∉ ReciprocityTheory.AnForm.R.conePts R.D ∧ Ψ (segre (R.pt x)) 0 ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResFibreFinite».«resW_injOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResFibreFinite_resW_injOn_d99cf9f5d8b5
