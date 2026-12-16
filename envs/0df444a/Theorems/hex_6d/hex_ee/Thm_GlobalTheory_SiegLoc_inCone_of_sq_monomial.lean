-- Prove2me | Theorems.hex_6d.hex_ee.Thm_GlobalTheory_SiegLoc_inCone_of_sq_monomial
-- name    : GlobalTheory.SiegLoc.inCone_of_sq_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:43:05.069367+00:00
-- url     : https://prove2.me/theorems/6deed658-7051-5236-a99a-c1bb58a169ca
-- title:
--   Sieg Loc: in Cone of sq monomial
-- statement:
--   The Sieg Loc construction uses the in Cone of sq monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfCoordinateSquares.lean#L15-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfCoordinateSquares.lean#L15-L70

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_8a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.inCone_of_sq_monomial (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (Dg : DegPre R) (m : ℕ)
    (t : Fin m → R) (k : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ Dg.X) (hs : ∀ i y z, γ i y z = γ i z y)
    (hp : ∀ i y, 0 ≤ γ i y y)
    (hm : ∀ y, ∃ (r : R) (u : Rˣ), PsiCoord Dg y r ∧ r ^ 2 = u * ∏ i, t i ^ (k * (γ i y y).toNat)) :
    InCone Dg γ := by sorry
