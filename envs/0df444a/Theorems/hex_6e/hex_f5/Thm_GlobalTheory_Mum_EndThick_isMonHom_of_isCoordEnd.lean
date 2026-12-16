-- Prove2me | Theorems.hex_6e.hex_f5.Thm_GlobalTheory_Mum_EndThick_isMonHom_of_isCoordEnd
-- name    : GlobalTheory.Mum.EndThick.isMonHom_of_isCoordEnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:38:01.419946+00:00
-- url     : https://prove2.me/theorems/6ef5bd8f-ee07-537f-9727-60c560119310
-- title:
--   End Thick: is Mon Hom of is Coord End
-- statement:
--   The End Thick construction uses the is Mon Hom of is Coord End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomThickenedGroupEndomorphismTorusCoordinat.lean#L27-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomThickenedGroupEndomorphismTorusCoordinat.lean#L27-L73

import Mathlib
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum.EndThick
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EndThick
open GlobalTheory.TorusCoord GlobalTheory.OLinearCompare

theorem GlobalTheory.Mum.EndThick.isMonHom_of_isCoordEnd : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (a a' : D.P.A ⟶ D.P.A) [IsMonHom a] [IsMonHom a'] (h' : D.X →+ D.X), (∀ χ, D.c (h' χ) = D.c χ ≫ a') → ∀ (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A a' a) rosatiε)), u.IsGen → LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) → ∀ (F : thickObj R I e G ⟶ thickObj R I e G), IsCoordEnd g a a' h' u F → IsMonHom F := by sorry
