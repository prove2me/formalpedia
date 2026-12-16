-- Prove2me | Theorems.hex_ae.hex_f8.Thm_GlobalTheory_T_isMonHom_thickenedGroup_endomorphism_torusCoordinates
-- name    : GlobalTheory.T.isMonHom_thickenedGroup_endomorphism_torusCoordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:14:41.98139+00:00
-- url     : https://prove2.me/theorems/aef83884-5615-5567-bc4f-93a9dbef1222
-- title:
--   T: is Mon Hom thickened Group endomorphism torus Coordinates
-- statement:
--   The T construction uses the is Mon Hom thickened Group endomorphism torus Coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomThickenedGroupEndomorphismTorusCoordinatStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomThickenedGroupEndomorphismTorusCoordinatStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinat
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_b8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomThickenedGroupEndomorphismTorusCoordinatStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isMonHom_thickenedGroup_endomorphism_torusCoordinates : ∀ {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (a a' : D.P.A ⟶ D.P.A) [IsMonHom a] [IsMonHom a'] (h' : D.X →+ D.X), (∀ χ, D.c (h' χ) = D.c χ ≫ a') → ∀ (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A a' a) rosatiε)), u.IsGen → LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L) → ∀ (F : thickObj R I e G ⟶ thickObj R I e G), IsCoordEnd g a a' h' u F → IsMonHom F := by sorry
