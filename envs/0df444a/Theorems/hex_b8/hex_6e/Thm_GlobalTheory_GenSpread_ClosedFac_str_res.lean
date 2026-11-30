-- Prove2me | Theorems.hex_b8.hex_6e.Thm_GlobalTheory_GenSpread_ClosedFac_str_res
-- name    : GlobalTheory.GenSpread.ClosedFac.str_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:12.374147+00:00
-- url     : https://prove2.me/theorems/b86ef296-8422-563c-a34e-cbadea0514d6
-- title:
--   Closed Fac: str res
-- statement:
--   The Closed Fac construction uses the str res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionGenericUnitLocus.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClosedImmersionGenericUnitLocus.lean#L26-L28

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

theorem GlobalTheory.GenSpread.ClosedFac.str_res {H : Scheme.{0}} (q : H ⟶ Sp R) (U : H.Opens) (a : R) :
    str q U a = H.presheaf.map (homOfLE le_top).op (str q ⊤ a) := by sorry
