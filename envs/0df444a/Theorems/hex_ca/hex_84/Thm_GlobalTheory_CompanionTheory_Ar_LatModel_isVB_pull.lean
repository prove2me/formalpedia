-- Prove2me | Theorems.hex_ca.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_isVB_pull
-- name    : GlobalTheory.CompanionTheory.Ar.LatModel.isVB_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:48:18.877874+00:00
-- url     : https://prove2.me/theorems/ca8494b5-6877-431a-8be6-4da4f7b26b47
-- title:
--   Lat Model: is VB pull
-- statement:
--   The Lat Model construction uses the is VB pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L231-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L231-L261

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}

theorem GlobalTheory.CompanionTheory.Ar.LatModel.isVB_pull {F : Type} [AddCommGroup F] [Module Ω' F] {f : X' ⟶ X} {i : Ω →+* Ω'}
    (h : Dominates ξ' ξ f i) (j : E →+ F) (hj : ∀ (a : Ω) e, j (a • e) = i a • j e)
    (hli : ∀ {r : ℕ} (b : Fin r → E), LinearIndependent Ω b → LinearIndependent Ω' (j ∘ b))
    {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (hL : L.IsVB r V) :
    (L.pull ξ' f j).IsVB r (Submodule.span Ω' (j '' V)) := by sorry
