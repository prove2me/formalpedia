-- Prove2me | Theorems.hex_8d.hex_17.Thm_PositivityTheory_HtPt_Re_split_equiv
-- name    : PositivityTheory.HtPt.Re.split_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:22:47.02915+00:00
-- url     : https://prove2.me/theorems/8d175e3a-03c1-4e90-b756-9ca42d6b0afe
-- title:
--   Re: split equiv
-- statement:
--   The Re construction uses the split equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L97-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L97-L146

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Re.split_equiv {N N₁ N₂ : Type} (i₁ : N₁ → N) (q₁ : N → N₁) (i₂ : N₂ → N) (q₂ : N → N₂)
    (L S : Submodule R (N → C)) (L₁ S₁ : Submodule R (N₁ → C)) (L₂ S₂ : Submodule R (N₂ → C))
    (hq₁ : ∀ y, q₁ (i₁ y) = y) (hq₂ : ∀ y, q₂ (i₂ y) = y)
    (rL₁ : ∀ g ∈ L, (fun y => g (i₁ y)) ∈ L₁) (rL₂ : ∀ g ∈ L, (fun y => g (i₂ y)) ∈ L₂)
    (rS₁ : ∀ g ∈ S, (fun y => g (i₁ y)) ∈ S₁) (rS₂ : ∀ g ∈ S, (fun y => g (i₂ y)) ∈ S₂)
    (sL₁ : ∀ h ∈ L₁, (fun x => h (q₁ x)) ∈ L) (sL₂ : ∀ h ∈ L₂, (fun x => h (q₂ x)) ∈ L)
    (sS₁ : ∀ h ∈ S₁, (fun x => h (q₁ x)) ∈ S) (sS₂ : ∀ h ∈ S₂, (fun x => h (q₂ x)) ∈ S)
    (c₁ : ∀ h ∈ L₂, (fun y => h (q₂ (i₁ y))) ∈ S₁) (c₂ : ∀ h ∈ L₁, (fun y => h (q₁ (i₂ y))) ∈ S₂)
    (dec : ∀ g ∈ L, (fun x => g x - g (i₁ (q₁ x)) - g (i₂ (q₂ x))) ∈ S) :
    Nonempty ((L ⧸ S.comap L.subtype) ≃ₗ[R]
      ((L₁ ⧸ S₁.comap L₁.subtype) × (L₂ ⧸ S₂.comap L₂.subtype))) := by sorry
