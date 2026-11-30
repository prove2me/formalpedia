-- Prove2me | Theorems.hex_86.hex_4d.Thm_GlobalTheory_GenSpread_ClosedFac_eq_zero_of_app_eq_zero
-- name    : GlobalTheory.GenSpread.ClosedFac.eq_zero_of_app_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:34.582666+00:00
-- url     : https://prove2.me/theorems/864de059-f5e7-5d28-9734-a6346b68025a
-- title:
--   Closed Fac: eq zero of app eq zero
-- statement:
--   The Closed Fac construction uses the eq zero of app eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionGenericUnitLocus.lean#L40-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionGenericUnitLocus.lean#L40-L55

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_StructureHomApply
import Definitions.hex_1f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionGenericUnitLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.GenSpread GlobalTheory.GenSpread.ClosedFac
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R]

theorem GlobalTheory.GenSpread.ClosedFac.eq_zero_of_app_eq_zero {H : Scheme.{0}} {U : H.Opens} (hU : IsAffineOpen U) {B : CommRingCat.{0}}
    (f : Γ(H, U) ⟶ B) (s : Γ(H, U)) (hs : (Spec.map f ≫ hU.fromSpec).app U s = 0) : f s = 0 := by sorry
