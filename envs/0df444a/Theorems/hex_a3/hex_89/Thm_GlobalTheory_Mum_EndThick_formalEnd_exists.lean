-- Prove2me | Theorems.hex_a3.hex_89.Thm_GlobalTheory_Mum_EndThick_formalEnd_exists
-- name    : GlobalTheory.Mum.EndThick.formalEnd_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:37.206049+00:00
-- url     : https://prove2.me/theorems/a38992f3-2d0b-594d-b5e6-a32618a266e2
-- title:
--   End Thick: formal End exists
-- statement:
--   The End Thick construction uses the formal End exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointEndomorphismsActionUniformisedThick.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointEndomorphismsActionUniformisedThick.lean#L44-L53

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_1d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndDataSymmAndOfOAct
import Definitions.hex_a4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThickenedGroupEndomorphismTorusCoordinatesStatement
import Definitions.hex_b8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinatStatement
import Definitions.hex_a8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTorusViaCharactersStatement
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedGroupEndomorphismTransitionCompatStatement
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismsActionUniformisedThick
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EndThick

theorem GlobalTheory.Mum.EndThick.formalEnd_exists : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ (a a' : D.toPre.P.A ⟶ D.toPre.P.A) (h h' : D.toPre.X →+ D.toPre.X), EndData D.toPre a a' h h' → ∃ b, FormalEnd U.toUnifPre a h' b := by sorry
