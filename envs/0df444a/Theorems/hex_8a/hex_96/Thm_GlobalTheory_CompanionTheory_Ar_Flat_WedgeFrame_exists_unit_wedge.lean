-- Prove2me | Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_exists_unit_wedge
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.exists_unit_wedge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:08.68365+00:00
-- url     : https://prove2.me/theorems/8a96c07b-7920-5809-82fa-237a0af6a46b
-- title:
--   Wedge Frame: exists unit wedge
-- statement:
--   The Wedge Frame construction uses the exists unit wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L36-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitWedge.lean#L36-L65

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

theorem GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.exists_unit_wedge {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] (R : Subring Ω)
    [IsLocalRing R] (A : Submodule R E) (p : ℕ) (ω : ⋀[Ω]^p E) (hω : ω ≠ 0)
    (H : Submodule.span R {w : ⋀[Ω]^p E | ∃ b : Fin p → E, (∀ i, b i ∈ A) ∧
      w = exteriorPower.ιMulti Ω p b} = Submodule.span R {ω}) :
    ∃ (b : Fin p → E) (r : R), (∀ i, b i ∈ A) ∧ IsUnit r ∧
      exteriorPower.ιMulti Ω p b = (r : Ω) • ω := by sorry
